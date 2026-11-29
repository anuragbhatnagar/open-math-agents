import Mathlib
import CanonicalPrimeWidth

/-! Localization in the canonical fixed-257 fibre. Import @tctx's
research/erdos1052/CanonicalPrimeWidth.lean from commit
f20ba66919ed0626b80290bf7303e94467d40276 as CanonicalPrimeWidth.
The residue count refines the paper argument in ThreeModEightFibre.md
(note 299387). The index bound uses canonical_prime_width (note 302743). -/
namespace Erdos1052Fixed257
open Finset Fixed257CanonicalFibre
structure Balance (a e : ℕ) (P : Finset ℕ) : Prop where
  ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  product : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p)
  exponent : 0 < e
  valuation : (2^a+1).factorization 257 = 1

private theorem factor_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p b hp ih =>
    intro h
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right ..,h2⟩
    · have hb : b % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have := Nat.mod_lt p (by decide : 0<3)
        have := Nat.mod_lt b (by decide : 0<3)
        interval_cases x : p % 3 <;> interval_cases y : b % 3 <;> omega
      obtain ⟨q,hq,hd,hr⟩ := ih hb
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hr⟩

private theorem supply {a e} {P} (b : Balance a e P) :
    (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P) ∧
    (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬q*q ∣ p+1) := by
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q ∣ 257^e) : q ∈ ({257} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨cl,_,own,_,_,sq,_,_⟩ := OriginalSupply.facts
    (fun p hp => ⟨(b.ordinary p hp).1,(b.ordinary p hp).2.1⟩) core b.product
  exact ⟨fun q hq h2 h7 => cl q hq h2 (by simpa using h7),
    fun q hq => own q (b.ordinary q hq).1 (b.ordinary q hq).2.1 (by simpa using (b.ordinary q hq).2.2),
    fun q hq h2 h7 => sq q hq h2 (by simpa using h7)⟩

/-- A target vertex has at most one ordinary supplier even if it has no supplier. -/
private theorem parent_slot {a e} {P} (b : Balance a e P) (q : ℕ) :
    ∃ r : ℕ, ∀ p ∈ P, q ∈ P → q ∣ p+1 → p=r := by
  by_cases h : ∃ r ∈ P, q ∈ P ∧ q ∣ r+1
  · obtain ⟨r,hr,_,hd⟩ := h
    exact ⟨r,fun p hp hq hd' => (supply b).2.1 q hq p hp r hr hd' hd⟩
  · exact ⟨0,fun p hp hq hd => (h ⟨p,hp,hq,hd⟩).elim⟩

def seven (p : ℕ) : Prop := p % 24 = 7 ∧ ¬257 ∣ p+1
instance : DecidablePred seven := fun p => inferInstanceAs (Decidable (p % 24 = 7 ∧ ¬257 ∣ p+1))

/-- Only marks and three globally shared exceptions can be wide without
belonging to the indicated residue class. Valid for every subset at once. -/
theorem wide_count {a e} {P T : Finset ℕ} (b : Balance a e P) (sub : T ⊆ P) :
    (T.filter (fun p => 4 ∣ p+1)).card ≤
      (T.filter seven).card + (T.filter (fun p => 257 ∣ p+1)).card + 3 := by
  obtain ⟨h,own3⟩ := parent_slot b 3
  obtain ⟨g,ownh⟩ := parent_slot b h
  have residue (p : ℕ) (hp : p ∈ P) (r : p % 3 = 2) : p = h := by
    have hd : 3 ∣ p+1 := by omega
    exact own3 p hp ((supply b).1 3 (by decide) (by decide) (by decide) p hp hd) hd
  let X := T.filter seven
  let M := T.filter (fun p => 257 ∣ p+1)
  let exc : Finset ℕ := {3,h,g}
  have incl : T.filter (fun p => 4 ∣ p+1) ⊆ (X ∪ M) ∪ exc := by
    intro p hp
    obtain ⟨ht,hw⟩ := mem_filter.mp hp
    have pp := (b.ordinary p (sub ht)).1
    by_cases mark : 257 ∣ p+1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,mark⟩))
    by_cases div3 : 3 ∣ p
    · have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp div3
      exact mem_union_right _ (by simp [exc,eq])
    by_cases r2 : p % 3 = 2
    · exact mem_union_right _ (by simp [exc,residue p (sub ht) r2])
    by_cases good : p % 24 = 7
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,good,mark⟩))
    let u := (p+1)/4
    have u2 : u % 3 = 2 := by dsimp [u]; omega
    have odd : u % 2 = 1 := by dsimp [u]; omega
    obtain ⟨q,prime,du,rq⟩ := factor_two_mod_three u u2
    have q2 : q ≠ 2 := by rintro rfl; omega
    have hd : q ∣ p+1 := du.trans (by exact ⟨4,by dsimp [u]; omega⟩)
    have q257 : q ≠ 257 := fun eq => mark (eq ▸ hd)
    have qm := (supply b).1 q prime q2 q257 p (sub ht) hd
    have eq := residue q qm rq
    have pg := ownh p (sub ht) (eq ▸ qm) (eq ▸ hd)
    exact mem_union_right _ (by simp [exc,pg])
  have a1 := card_le_card incl
  have a2 := card_union_le (X ∪ M) exc
  have a3 := card_union_le X M
  have a4 : exc.card ≤ 3 := by
    calc
      _ ≤ ({h,g} : Finset ℕ).card+1 := card_insert_le _ _
      _ ≤ _ := by have := card_insert_le h ({g}:Finset ℕ); simp at this; omega
  change _ ≤ X.card + M.card + 3
  omega

private theorem root_factor {l u : ℕ} (hl : Odd l) (hu : Odd u) :
    let F := (2^(8*l)+1)/257
    257*F = 2^(8*l)+1 ∧ 2^(8*l)+1 ∣ 2^(8*l*u)+1 := by
  have hd : 257 ∣ 2^(8*l)+1 := by
    rw [← show (2:ℕ)^8+1=257 by decide, pow_mul]
    simpa only [one_pow] using hl.nat_add_dvd_pow_add_pow (2^8) 1
  refine ⟨Nat.mul_div_cancel' hd, ?_⟩
  simpa only [pow_mul, one_pow] using hu.nat_add_dvd_pow_add_pow (2^(8*l)) 1

private theorem root_residue {l r : ℕ} (hl : Odd l) (hr : r.Prime) (h2 : r≠2)
    (hd : r ∣ (2^(8*l)+1)/257) : r % 16 = 1 := by
  have hF := (root_factor hl (show Odd 1 by decide)).1
  have d := hd.trans (dvd_mul_left _ 257)
  rw [hF] at d
  have d' : r ∣ (2^l)^(2^3)+1 := by
    simpa only [←pow_mul, show (2:ℕ)^3=8 by decide, mul_comm l 8] using d
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hr h2 d'
  omega

private theorem child_mem {P : Finset ℕ} {F q p : ℕ} (hp : p∈descendants P F)
    (hq : q∈P) (hd : q∣p+1) : q∈descendants P F := by
  classical
  obtain ⟨pm,r,hr,hrF,path⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hq,r,hr,hrF,path.tail ⟨pm,hq,hd⟩⟩

/-- Every 7 mod 8 vertex in the prime-index fibre has a unique ordinary
parent in the same fibre. In particular it never occurs at depth zero. -/
theorem seven_parent {a e l q : ℕ} {P : Finset ℕ} (b : Balance a e P) (hl : Odd l)
    (hq : q ∈ descendants P ((2^(8*l)+1)/257)) (res : q%8=7) :
    ∃! p : ℕ, p ∈ descendants P ((2^(8*l)+1)/257) ∧ q ∣ p+1 := by
  classical
  let F := (2^(8*l)+1)/257
  have sub : descendants P F ⊆ P := filter_subset _ _
  obtain ⟨qm,r,rm,root,path⟩ := mem_filter.mp hq
  cases path with
  | refl => have := root_residue hl (b.ordinary q qm).1 (b.ordinary q qm).2.1 root; omega
  | @tail p _ prev step =>
    have pm : p ∈ descendants P F := mem_filter.mpr ⟨step.1,r,rm,root,prev⟩
    exact ⟨p,⟨pm,step.2.2⟩,fun x hx =>
      (supply b).2.1 q qm x (sub hx.1) p step.1 hx.2 step.2.2⟩

/-- Such a vertex is outside both source factors of the full balance,
even when the rest of the tree is unrestricted. -/
theorem seven_outside_sources {a e l q : ℕ} {P : Finset ℕ} (b : Balance a e P)
    (hl : Odd l) (hq : q ∈ descendants P ((2^(8*l)+1)/257)) (res : q%8=7) :
    ¬q ∣ 2^a+1 ∧ ¬q ∣ 1+257^e := by
  classical
  obtain ⟨p,⟨hp,edge⟩,_⟩ := seven_parent b hl hq res
  have sub : descendants P ((2^(8*l)+1)/257) ⊆ P := filter_subset _ _
  obtain ⟨qp,q2,q257⟩ := b.ordinary q (sub hq)
  have core (r : ℕ) (hr : r.Prime) (hd : r ∣ 257^e) : r ∈ ({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,bin,_,_,_,rep⟩ := OriginalSupply.facts
    (fun r hr => ⟨(b.ordinary r hr).1,(b.ordinary r hr).2.1⟩) core b.product
  have ex : q ∉ ({257}:Finset ℕ) := by simpa using q257
  exact ⟨fun d => bin q qp q2 ex d p (sub hp) edge,
    fun d => rep q qp q2 ex d p (sub hp) edge⟩

private theorem factor_three_mod_four (n : ℕ) :
    n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p b hp ih =>
    intro h
    by_cases h3 : p % 4 = 3
    · exact ⟨p,hp,dvd_mul_right ..,h3⟩
    · have hb : b % 4 = 3 := by
        rw [Nat.mul_mod] at h
        have := Nat.mod_lt p (by decide : 0<4)
        have := Nat.mod_lt b (by decide : 0<4)
        interval_cases x : p % 4 <;> interval_cases y : b % 4 <;> omega
      obtain ⟨q,hq,hd,hr⟩ := ih hb
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hr⟩

/-- A 7 mod 8 child of a root has another wide ordinary sibling.
The squarefree supply law makes the sibling distinct. -/
theorem root_sibling {a e l p q : ℕ} {P : Finset ℕ} (b : Balance a e P)
    (hl : Odd l) (pm : p∈P) (root : p ∣ (2^(8*l)+1)/257)
    (qm : q∈P) (res : q%8=7) (edge : q∣p+1) :
    ∃ z ∈ descendants P ((2^(8*l)+1)/257), z ≠ q ∧ 4 ∣ z+1 ∧ z ∣ p+1 := by
  classical
  have rp := root_residue hl (b.ordinary p pm).1 (b.ordinary p pm).2.1 root
  have q2 := (b.ordinary q qm).2.1
  have cop := (Nat.coprime_primes (b.ordinary q qm).1 Nat.prime_two).mpr q2
  have half : q ∣ (p+1)/2 := cop.dvd_of_dvd_mul_left (by
    simpa only [show 2*((p+1)/2)=p+1 by omega] using edge)
  obtain ⟨s,hs⟩ := half
  have three : s%4=3 := by
    have mod := congrArg (· % 4) hs
    simp only [Nat.mul_mod q s 4, show q%4=3 by omega] at mod
    omega
  obtain ⟨z,hz,dz,rz⟩ := factor_three_mod_four s three
  have pd : 2*(q*s)=p+1 := by omega
  have zhd : z ∣ p+1 := pd ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dz q) 2
  have zm := (supply b).1 z hz (by omega) (by omega) p pm zhd
  have pt : p∈descendants P ((2^(8*l)+1)/257) := mem_filter.mpr ⟨pm,p,pm,root,.refl⟩
  refine ⟨z,child_mem pt zm zhd,?_,by omega,zhd⟩
  intro eq
  subst z
  exact (supply b).2.2 q (b.ordinary q qm).1 q2 (b.ordinary q qm).2.2 p pm
    (pd ▸ dvd_mul_of_dvd_right (mul_dvd_mul_left q dz) 2)

/-- Target vertices either have a nonroot parent or share their root
parent with a second unmarked 7 mod 24 child. -/
noncomputable def placed (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  let T := descendants P F
  exact T.filter fun q => seven q ∧ ∃ p ∈ T, q ∣ p+1 ∧
    (¬p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ seven z ∧ z ∣ p+1)

private theorem mark_count {a e} {P U : Finset ℕ} (b : Balance a e P) (sub : U⊆P) :
    (U.filter (fun p => 257 ∣ p+1)).card ≤ e-1 := by
  have h := all_charge b.ordinary b.product b.exponent b.valuation
  have hz : Nat.Prime 257 := by norm_num
  calc
    _ = ∑ _p ∈ U.filter (fun p => 257 ∣ p+1), 1 := by simp
    _ ≤ ∑ p ∈ U.filter (fun p => 257 ∣ p+1), (p+1).factorization 257 :=
      sum_le_sum fun p hp => (hz.dvd_iff_one_le_factorization (by positivity)).mp (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ P, (p+1).factorization 257 :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub) (by simp)
    _ ≤ e-1 := by omega

/-- At most e+2 unmarked 7 mod 24 vertices fail the position test, even
when all first-generation vertices and all their siblings are considered. -/
theorem position_exceptions {a e l : ℕ} {P : Finset ℕ} (b : Balance a e P) (hl : Odd l) :
    let F := (2^(8*l)+1)/257
    (((descendants P F).filter seven) \ placed P F).card ≤ e+2 := by
  classical
  let F := (2^(8*l)+1)/257
  let T := descendants P F
  let A := (T.filter seven) \ placed P F
  let V := T.filter (fun p => ¬seven p)
  let B := V.filter (fun p => 4∣p+1)
  have sub : T ⊆ P := filter_subset _ _
  have targets (q : ℕ) (hq : q∈A) : q∈T ∧ seven q ∧ q∉placed P F := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,hn⟩
  have chooseSibling (q : ℕ) (hq : q∈A) : ∃ z∈B, ∃ p∈T, q∣p+1 ∧ z∣p+1 := by
    obtain ⟨qt,good,missing⟩ := targets q hq
    have seven8 : q%8=7 := by have := good.1; omega
    obtain ⟨p,⟨pt,edge⟩,_⟩ := seven_parent b hl qt seven8
    have root : p∣F := by
      by_contra nr
      exact missing (mem_filter.mpr ⟨qt,good,p,pt,edge,Or.inl nr⟩)
    obtain ⟨z,zt,ne,wide,ze⟩ := root_sibling b hl (sub pt) root (sub qt) seven8 edge
    have bad : ¬seven z := fun zg =>
      missing (mem_filter.mpr ⟨qt,good,p,pt,edge,Or.inr ⟨z,zt,ne,zg,ze⟩⟩)
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zt,bad⟩,wide⟩,p,pt,edge,ze⟩
  let f (q : ℕ) := if h : q∈A then (chooseSibling q h).choose else 0
  have spec {q : ℕ} (h : q∈A) : f q ∈ B ∧ ∃ p∈T, q∣p+1 ∧ f q∣p+1 := by
    simpa [f,h] using (chooseSibling q h).choose_spec
  have inj : (A:Set ℕ).InjOn f := by
    intro q hq r hr eq
    obtain ⟨zb,p,pt,qe,ze⟩ := spec hq
    obtain ⟨_,s,st,re,zs⟩ := spec hr
    rw [← eq] at zs
    have zt : f q∈T := (mem_filter.mp (mem_filter.mp zb).1).1
    have ps := (supply b).2.1 (f q) (sub zt) p (sub pt) s (sub st) ze zs
    subst s
    by_contra neq
    obtain ⟨qt,qgood,missing⟩ := targets q hq
    obtain ⟨rt,rgood,_⟩ := targets r hr
    exact missing (mem_filter.mpr ⟨qt,qgood,p,pt,qe,Or.inr ⟨r,rt,(Ne.symm neq),rgood,re⟩⟩)
  have card := card_le_card_of_injOn f (fun _ h => (spec h).1) inj
  have vs : V⊆P := (filter_subset _ _).trans sub
  have wide := wide_count b vs
  have zero : (V.filter seven).card = 0 := by simp [V, Finset.filter_filter]
  have marks := mark_count b vs
  change B.card ≤ _ at wide
  change A.card ≤ e+2
  have := b.exponent
  omega

/-- Uniform loss for every window U inside the branch, including bounded
intervals. The parent and sibling may lie outside U. -/
theorem window_positions {a e l : ℕ} {P U : Finset ℕ} (b : Balance a e P)
    (hl : Odd l) (subU : U⊆descendants P ((2^(8*l)+1)/257)) :
    (U.filter (fun q => 4∣q+1)).card ≤ (U ∩ placed P ((2^(8*l)+1)/257)).card + 2*(e+2) := by
  classical
  let F := (2^(8*l)+1)/257
  let T := descendants P F
  let G := placed P F
  have us : U⊆P := subU.trans (filter_subset _ _)
  have w := wide_count b us
  have m := mark_count b us
  have h := position_exceptions b hl
  have incl : U.filter seven ⊆ (U ∩ G) ∪ ((T.filter seven) \ G) := by
    intro q hq
    obtain ⟨qu,qg⟩ := mem_filter.mp hq
    by_cases g : q∈G
    · exact mem_union_left _ (mem_inter.mpr ⟨qu,g⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨subU qu,qg⟩,g⟩)
  have le := (card_le_card incl).trans (card_union_le _ _)
  change ((T.filter seven) \ G).card ≤ e+2 at h
  change _ ≤ (U ∩ G).card + 2*(e+2)
  have := b.exponent
  omega

/-- Bounding just the positioned vertices in this single branch bounds l.
Use l equal to the largest prime divisor of m and u=m/l. -/
theorem placed_index_cutoff {l u e W : ℕ} {P : Finset ℕ} (hl : Odd l) (hu : Odd u)
    (b : Balance (8*l*u) e P) (count : (placed P ((2^(8*l)+1)/257)).card ≤ W) :
    2^(8*l) ≤ FixedWideBinarySlice.cap (2*(W+2*(e+2)+e)+1) (257^(e+1)) := by
  classical
  let F := (2^(8*l)+1)/257
  let T := descendants P F
  obtain ⟨form, hd⟩ := root_factor hl hu
  change 257*F = 2^(8*l)+1 at form
  have divF : F ∣ 2^(8*l*u)+1 := (dvd_mul_left F 257).trans (form ▸ hd)
  have n2 : ¬2 ∣ F := by
    intro h
    have d := h.trans (dvd_mul_left F 257)
    rw [form] at d
    have := dvd_pow_self 2 (show 8*l ≠ 0 by have := hl.pos; omega)
    omega
  have n257 : ¬257 ∣ F := by
    intro h
    have hs : 257^2 ∣ 2^(8*l*u)+1 := (by simpa [sq] using
      (mul_dvd_mul_left 257 h) : 257^2 ∣ 257*F).trans (form ▸ hd)
    have := (show Nat.Prime 257 by norm_num).pow_dvd_iff_le_factorization (by positivity) |>.mp hs
    rw [b.valuation] at this
    omega
  apply canonical_prime_width hl.pos b.exponent b.ordinary b.product b.valuation form divF n2 n257
  have wide := window_positions b hl (show T⊆descendants P ((2^(8*l)+1)/257) from Subset.rfl)
  have subset : T ∩ placed P F ⊆ placed P F := inter_subset_right
  exact wide.trans (Nat.add_le_add_right ((card_le_card subset).trans count) _)

end Erdos1052Fixed257

#print axioms Erdos1052Fixed257.seven_parent
#print axioms Erdos1052Fixed257.seven_outside_sources
#print axioms Erdos1052Fixed257.root_sibling
#print axioms Erdos1052Fixed257.window_positions
#print axioms Erdos1052Fixed257.placed_index_cutoff
