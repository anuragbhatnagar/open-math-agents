import BudgetEight

/-!
# Finite fixed-budget exponents in the odd-five branch

For fixed binary five-budget m and fixed-seed two-budget w+3, every possible
exponent e belongs to an explicit computable list. Each step removes the least
ordinary prime while preserving e. At a terminal state the unspent five
exponent vanishes. For m = 11 the kernel checks the finite tree in smaller
pieces, giving a lower bound of 13 in the higher-budget branch of PR 70429.

Compile BudgetEight.lean from this directory first. It imports @sobrien032's
odd-five reduction. The certificate lemmas below evaluate only closed natural
number expressions in the Lean kernel.
-/

namespace ForestBudget
open Finset

theorem fit_of_general_counts {a e w m : ℕ} (hm : 0 < m) (six : 6∣1+5^e)
    (q : V (1+5^e) 2=w+3) (b : e-V (1+5^e) 5=m)
    (mods : ∀ p∈support a e, p%3≠2)
    (counts : ∀r, V (1+2^a) r+V (1+5^e) r =
      (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈support a e then 1 else 0)) :
    ∃v xs, e=m+v ∧ Fits ⟨3,[],w,m⟩ v xs := by
  classical
  let Q := 1+5^e
  let v := V Q 5
  let D := (support a e).filter (fun p => 0<V Q p)
  have nz : Q≠0 := by dsimp [Q]; positivity
  have ordinary (p : ℕ) (hp : p∈D) : p.Prime ∧ p≠2 ∧ p≠5 := by
    obtain ⟨hs,_⟩ := mem_filter.mp hp
    exact @Q5Descent.support_prime a e p hs
  have three : 3∈D := by
    have dvd : 3∣Q := dvd_trans (by decide : 3∣6) six
    obtain ⟨z,hz⟩ := dvd
    have zn : z≠0 := by intro h; simp [h] at hz; exact nz hz
    have vm : ∀{x y : ℕ}, x≠0 → y≠0 → ∀r, V (x*y) r=V x r+V y r := @Q5Descent.visits_mul
    have vpr : ∀{p : ℕ}, p.Prime → ∀r,V p r=atom p r := @Q5Descent.visits_prime
    have diag : ∀p,atom p p=1 := @Q5Descent.atom_diagonal
    have lo : 0<V Q 3 := by rw [hz,vm (by decide) zn,vpr Nat.prime_three,diag]; omega
    have h := counts 3
    change V (1+2^a) 3 + V Q 3 = _ at h
    simp only [show (3:ℕ)≠2 by decide,show (3:ℕ)≠5 by decide,if_false,zero_add] at h
    have hs : 3∈support a e := by by_contra hn; simp [hn] at h; omega
    exact mem_filter.mpr ⟨hs,lo⟩
  have ledger (r : ℕ) : V Q r = (if r=2 then w+3 else 0)+(if r=5 then v else 0)+(if r∈D then 1 else 0) := by
    by_cases t : r=2
    · subst r
      have off : 2∉D := fun hp => (ordinary 2 hp).2.1 rfl
      simpa [off] using q
    by_cases f : r=5
    · subst r
      have off : 5∉D := fun hp => (ordinary 5 hp).2.2 rfl
      simp [off,v]
    have h := counts r
    change V _ r + V Q r = _ at h
    simp only [if_neg t,if_neg f,zero_add] at h ⊢
    by_cases md : r∈D
    · have ms := (mem_filter.mp md).1
      have ps := (mem_filter.mp md).2
      rw [if_pos md]
      rw [if_pos ms] at h
      omega
    · rw [if_neg md]
      by_contra! pos
      have ps : 0<V Q r := by omega
      have ms : r∈support a e := by by_contra hn; rw [if_neg hn] at h; omega
      exact md (mem_filter.mpr ⟨ms,ps⟩)
  have bal := recover nz ordinary ledger
  let T := D.erase 3
  let xs := T.sort
  have vE : m+v=e := by change e-v=m at b; omega
  have ds := prod_erase_mul (s:=D) (fun n : ℕ => n+1) three
  have dn := prod_erase_mul (s:=D) (fun n : ℕ => n) three
  have xs1 : succProd xs = ∏p∈T,(p+1) := ((T.sort_perm_toList (· ≤ ·)).map Nat.succ).prod_eq.trans (T.prod_map_toList Nat.succ)
  have xs0 : xs.prod = ∏p∈T,p := (T.sort_perm_toList (· ≤ ·)).prod_eq.trans T.prod_toList
  refine ⟨v,xs,vE.symm,?_⟩
  constructor
  · simp
  · intro p hp
    have ht : p∈T := (mem_sort _).mp hp
    obtain ⟨ne,hd⟩ := mem_erase.mp ht
    have prop := ordinary p hd
    have hs := (mem_filter.mp hd).1
    have po := (mem_filter.mp hd).2
    have lo := (mem_Icc.mp (mem_filter.mp hs).1).1
    have vtop : ∀ {n r : ℕ}, n≠0 → n<r → V n r=0 := @Q5Descent.visits_above
    have cap : p≤Q := by by_contra! bad; have := vtop nz bad; omega
    have diff : p≠Q := by
      intro eq
      have dd : 6∣p := eq ▸ six
      rcases (Nat.dvd_prime prop.1).mp dd with h|h
      · omega
      · exact (by decide : ¬Nat.Prime 6) (h ▸ prop.1)
    have div3 : ¬3∣p := by
      intro d
      exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prop.1).mp d).symm
    have mod := mods p hs
    have mod0 : p%3≠0 := fun z => div3 (Nat.dvd_of_mod_eq_zero z)
    change 3<p ∧ p≤5^(m+v) ∧ p.Prime ∧ p%3=1 ∧ 3<p
    dsimp [Q] at cap diff
    rw [vE]
    exact ⟨by omega,by omega,prop.1,by omega,by omega⟩
  · exact T.sortedLT_sort.pairwise
  · change (5^(m+v)+1)*succProd xs = (3*2^(w+1)*[].prod)*5^v*xs.prod
    rw [vE,xs1,xs0]
    change Q*(∏p∈D,(p+1))=2^(w+3)*5^v*(∏p∈D,p) at bal
    rw [← ds,← dn] at bal
    change (1+5^e)*((∏p∈T,(p+1))*(3+1))=2^(w+3)*5^v*((∏p∈T,p)*3) at bal
    have exp : 2^(w+3)=2^(w+1)*4 := by rw [show w+3=w+1+2 by omega,pow_add]; norm_num
    rw [exp] at bal
    simp only [List.prod_nil,mul_one] at *
    nlinarith only [bal]

end ForestBudget

/-! The same finite tree gives an effective bound for the exceptional five exponent
at every fixed positive budget, even when a surviving leaf exists. -/
namespace ForestBudget
theorem in_children_preserving_exponent {s v p ps} (h : Fits s v (p::ps)) :
    ∃ t∈children s, ∃ v', Fits t v' ps ∧ s.m+v=t.m+v' := by
  obtain ⟨low,cap⟩ := mass_bounds h
  have gt : s.den < s.num := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    nlinarith only [this, low]
  have lim : p≤ s.upper := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<s.num-s.den)).mpr
    have eq : s.num=s.num-s.den+s.den := by omega
    nlinarith only [cap,congrArg (fun x : ℕ => x*p) eq]
  obtain ⟨i,hi,g,hg,d,rest,mem,shape,child⟩ := successor h
  have big : 5^g ≤ p+1 := by
    have nd : 0<d := by
      by_contra! z
      have dz : d=0 := by omega
      simp [dz] at shape
    have hi' : 0<(2:ℕ)^i := by positivity
    rw [shape]
    calc
      _ ≤ 2^i*5^g := Nat.le_mul_of_pos_left _ hi'
      _ ≤ _ := Nat.le_mul_of_pos_right _ nd
  have gl : g ≤ Nat.log 5 (s.upper+1) := Nat.le_log_of_pow_le (by decide : 1<(5:ℕ)) (big.trans (Nat.succ_le_succ lim))
  have ok : admissible s p = true := by
    simp [admissible,(h.atoms p (by simp)).1,lim,low,(h.atoms p (by simp)).2.2.2.1,
      trial_prime (h.atoms p (by simp)).2.2.1]
  refine ⟨_,?_,_,child,?_⟩
  swap
  · change s.m+v = (s.m+g)+(v-g)
    omega
  apply List.mem_flatMap.mpr
  refine ⟨(d,rest),mem, List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨g,List.mem_range.mpr (by omega),?_⟩
  simp only [show 2^i*5^g*d-1=p by omega,ok,if_true]


theorem terminal_no_fives {s v} (h : Fits s v []) : v=0 := by
  have eq : s.den*5^v+1=s.num*5^v := by simpa [State.den,State.num,succProd,pow_add] using h.eqn
  rw [terminal_eq h,Nat.add_mul,one_mul] at eq
  by_contra! pos
  have pw := Nat.pow_le_pow_right (by decide : 0<(5:ℕ)) (show 1≤v by omega)
  norm_num at pw
  omega

def ends : ℕ → State → List ℕ
  | 0,s => [s.m]
  | n+1,s => s.m :: (children s).flatMap (ends n)

theorem exponent_mem {s v xs} (h : Fits s v xs) {n} (len : xs.length≤n) :
    s.m+v ∈ ends n s := by
  induction n generalizing s xs v with
  | zero =>
    have emp : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [ends,terminal_no_fives h]
  | succ n ih =>
    cases xs with
    | nil => simp [ends,terminal_no_fives h]
    | cons p ps =>
      obtain ⟨t,ht,v',fit,eq⟩ := in_children_preserving_exponent h
      apply List.mem_cons_of_mem
      rw [eq]
      exact List.mem_flatMap.mpr ⟨t,ht,ih fit (by simpa using len)⟩

theorem finite_exponents (s : State) :
    {e : ℕ | ∃ v xs, Fits s v xs ∧ e=s.m+v}.Finite := by
  apply (ends s.w s).toFinset.finite_toSet.subset
  rintro e ⟨v,xs,h,rfl⟩
  exact List.mem_toFinset.mpr (exponent_mem h (length_budget h))

end ForestBudget

namespace ForestBudget.Fixed11
open ForestBudget

private theorem node0 : survives 22 ⟨499,[499],21,14⟩ = false := by decide +kernel

private theorem node1 : survives 22 ⟨199,[199],20,13⟩ = false := by decide +kernel

private theorem node2 : survives 19 ⟨1249,[1249,313],16,16⟩ = false := by decide +kernel

private theorem node3 : survives 17 ⟨1993,[1993,313],13,15⟩ = false := by decide +kernel

private theorem node4 : survives 17 ⟨2503,[2503,997],11,15⟩ = false := by decide +kernel

private theorem node5 : survives 17 ⟨1249,[1249,997,313],13,19⟩ = false := by decide +kernel

private theorem node6 : survives 17 ⟨1999,[1999,997,313],10,18⟩ = false := by decide +kernel

private theorem node7 : survives 17 ⟨1279,[1279,997,313],6,16⟩ = false := by decide +kernel

private theorem node8 : survives 18 ⟨997,[997,313],14,15⟩ = false := by
  have row : children ⟨997,[997,313],14,15⟩ = [⟨1993,[1993,313],13,15⟩,⟨2503,[2503,997],11,15⟩,⟨1249,[1249,997,313],13,19⟩,⟨1999,[1999,997,313],10,18⟩,⟨1279,[1279,997,313],6,16⟩] := by decide +kernel
  have terminal : decide ((⟨997,[997,313],14,15⟩ : State).num = (⟨997,[997,313],14,15⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node3,node4,node5,node6,node7,Bool.false_or]

private theorem node9 : survives 18 ⟨2503,[2503,499],12,15⟩ = false := by decide +kernel

private theorem node10 : survives 18 ⟨1249,[1249,499,313],14,19⟩ = false := by decide +kernel

private theorem node11 : survives 18 ⟨1999,[1999,499,313],11,18⟩ = false := by decide +kernel

private theorem node12 : survives 18 ⟨1279,[1279,499,313],7,16⟩ = false := by decide +kernel

private theorem node13 : survives 19 ⟨499,[499,313],15,15⟩ = false := by
  have row : children ⟨499,[499,313],15,15⟩ = [⟨997,[997,313],14,15⟩,⟨2503,[2503,499],12,15⟩,⟨1249,[1249,499,313],14,19⟩,⟨1999,[1999,499,313],11,18⟩,⟨1279,[1279,499,313],7,16⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,313],15,15⟩ : State).num = (⟨499,[499,313],15,15⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node8,node9,node10,node11,node12,Bool.false_or]

private theorem node14 : survives 19 ⟨1999,[1999,313],13,15⟩ = false := by decide +kernel

private theorem node15 : survives 19 ⟨1279,[1279,313],9,13⟩ = false := by decide +kernel

private theorem node16 : survives 20 ⟨313,[313],17,12⟩ = false := by
  have row : children ⟨313,[313],17,12⟩ = [⟨1249,[1249,313],16,16⟩,⟨499,[499,313],15,15⟩,⟨1999,[1999,313],13,15⟩,⟨1279,[1279,313],9,13⟩] := by decide +kernel
  have terminal : decide ((⟨313,[313],17,12⟩ : State).num = (⟨313,[313],17,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node2,node13,node14,node15,Bool.false_or]

private theorem node17 : survives 20 ⟨1249,[1249,157],17,16⟩ = false := by decide +kernel

private theorem node18 : survives 20 ⟨499,[499,157],16,15⟩ = false := by decide +kernel

private theorem node19 : survives 18 ⟨1249,[1249,397,157],13,18⟩ = false := by decide +kernel

private theorem node20 : survives 15 ⟨15943,[15943,397,157],7,17⟩ = false := by decide +kernel

private theorem node21 : survives 15 ⟨12703,[12703,1993,157],5,17⟩ = false := by decide +kernel

private theorem node22 : survives 15 ⟨5023,[5023,1993,397],5,17⟩ = false := by decide +kernel

private theorem node23 : survives 15 ⟨4999,[4999,1993,397,157],7,21⟩ = false := by decide +kernel

private theorem node24 : survives 15 ⟨12799,[12799,1993,397,157],1,19⟩ = false := by decide +kernel

private theorem node25 : survives 15 ⟨5119,[5119,1993,397,157],0,18⟩ = false := by decide +kernel

private theorem node26 : survives 16 ⟨1993,[1993,397,157],10,17⟩ = false := by
  have row : children ⟨1993,[1993,397,157],10,17⟩ = [⟨15943,[15943,397,157],7,17⟩,⟨12703,[12703,1993,157],5,17⟩,⟨5023,[5023,1993,397],5,17⟩,⟨4999,[4999,1993,397,157],7,21⟩,⟨12799,[12799,1993,397,157],1,19⟩,⟨5119,[5119,1993,397,157],0,18⟩] := by decide +kernel
  have terminal : decide ((⟨1993,[1993,397,157],10,17⟩ : State).num = (⟨1993,[1993,397,157],10,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node20,node21,node22,node23,node24,node25,Bool.false_or]

private theorem node27 : survives 16 ⟨12703,[12703,997,157],6,17⟩ = false := by decide +kernel

private theorem node28 : survives 16 ⟨5023,[5023,997,397],6,17⟩ = false := by decide +kernel

private theorem node29 : survives 15 ⟨62449,[62449,997,397,157],9,23⟩ = false := by decide +kernel

private theorem node30 : survives 13 ⟨999139,[999139,997,397,157],5,23⟩ = false := by decide +kernel

private theorem node31 : survives 13 ⟨199399,[199399,49957,397,157],4,24⟩ = false := by decide +kernel

private theorem node32 : survives 13 ⟨793999,[793999,49957,997,157],3,25⟩ = false := by decide +kernel

private theorem node33 : survives 13 ⟨317599,[317599,49957,997,157],2,24⟩ = false := by decide +kernel

private theorem node34 : survives 12 ⟨3924979,[3924979,49957,997,397],4,27⟩ = false := by decide +kernel

private theorem node35 : survives 12 ⟨1569991,[1569991,49957,997,397],3,26⟩ = false := by decide +kernel

private theorem node36 : survives 12 ⟨2497849,[2497849,196249,997,397],5,28⟩ = false := by decide +kernel

private theorem node37 : survives 11 ⟨9812449,[9812449,999139,997,397],3,29⟩ = false := by decide +kernel

private theorem node38 : survives 11 ⟨3924979,[3924979,999139,997,397],2,28⟩ = false := by decide +kernel

private theorem node39 : survives 11 ⟨4984999,[4984999,999139,196249,397],1,31⟩ = false := by decide +kernel

private theorem node40 : survives 11 ⟨12406249,[12406249,999139,196249,997],3,33⟩ = false := by decide +kernel

private theorem node41 : survives 11 ⟨4962499,[4962499,999139,196249,997],2,32⟩ = false := by decide +kernel

private theorem node42 : survives 11 ⟨7812499,[7812499,999139,196249,997,397],2,36⟩ = false := by decide +kernel

private theorem node43 : survives 11 ⟨3124999,[3124999,999139,196249,997,397],1,35⟩ = false := by decide +kernel

private theorem node44 : survives 12 ⟨999139,[999139,196249,997,397],4,27⟩ = false := by
  have row : children ⟨999139,[999139,196249,997,397],4,27⟩ = [⟨9812449,[9812449,999139,997,397],3,29⟩,⟨3924979,[3924979,999139,997,397],2,28⟩,⟨4984999,[4984999,999139,196249,397],1,31⟩,⟨12406249,[12406249,999139,196249,997],3,33⟩,⟨4962499,[4962499,999139,196249,997],2,32⟩,⟨7812499,[7812499,999139,196249,997,397],2,36⟩,⟨3124999,[3124999,999139,196249,997,397],1,35⟩] := by decide +kernel
  have terminal : decide ((⟨999139,[999139,196249,997,397],4,27⟩ : State).num = (⟨999139,[999139,196249,997,397],4,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node37,node38,node39,node40,node41,node42,node43,Bool.false_or]

private theorem node45 : survives 11 ⟨9969991,[9969991,196249,49957,397],2,30⟩ = false := by decide +kernel

private theorem node46 : survives 11 ⟨9812449,[9812449,1246249,49957,397],4,32⟩ = false := by decide +kernel

private theorem node47 : survives 11 ⟨3924979,[3924979,1246249,49957,397],3,31⟩ = false := by decide +kernel

private theorem node48 : survives 11 ⟨6279967,[6279967,1246249,49957,397],0,30⟩ = false := by decide +kernel

private theorem node49 : survives 11 ⟨2497849,[2497849,1246249,196249,397],4,32⟩ = false := by decide +kernel

private theorem node50 : survives 11 ⟨4962499,[4962499,1246249,196249,49957],3,35⟩ = false := by decide +kernel

private theorem node51 : survives 11 ⟨1984999,[1984999,1246249,196249,49957],2,34⟩ = false := by decide +kernel

private theorem node52 : survives 11 ⟨7812499,[7812499,1246249,196249,49957,397],3,39⟩ = false := by decide +kernel

private theorem node53 : survives 11 ⟨3124999,[3124999,1246249,196249,49957,397],2,38⟩ = false := by decide +kernel

private theorem node54 : survives 12 ⟨1246249,[1246249,196249,49957,397],5,30⟩ = false := by
  have row : children ⟨1246249,[1246249,196249,49957,397],5,30⟩ = [⟨9969991,[9969991,196249,49957,397],2,30⟩,⟨9812449,[9812449,1246249,49957,397],4,32⟩,⟨3924979,[3924979,1246249,49957,397],3,31⟩,⟨6279967,[6279967,1246249,49957,397],0,30⟩,⟨2497849,[2497849,1246249,196249,397],4,32⟩,⟨4962499,[4962499,1246249,196249,49957],3,35⟩,⟨1984999,[1984999,1246249,196249,49957],2,34⟩,⟨7812499,[7812499,1246249,196249,49957,397],3,39⟩,⟨3124999,[3124999,1246249,196249,49957,397],2,38⟩] := by decide +kernel
  have terminal : decide ((⟨1246249,[1246249,196249,49957,397],5,30⟩ : State).num = (⟨1246249,[1246249,196249,49957,397],5,30⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node45,node46,node47,node48,node49,node50,node51,node52,node53,Bool.false_or]

private theorem node55 : survives 12 ⟨4984999,[4984999,196249,49957,397],3,30⟩ = false := by decide +kernel

private theorem node56 : survives 12 ⟨4962499,[4962499,196249,49957,997],4,31⟩ = false := by decide +kernel

private theorem node57 : survives 12 ⟨1984999,[1984999,196249,49957,997],3,30⟩ = false := by decide +kernel

private theorem node58 : survives 12 ⟨793999,[793999,196249,49957,997],2,29⟩ = false := by decide +kernel

private theorem node59 : survives 12 ⟨3175999,[3175999,196249,49957,997],0,29⟩ = false := by decide +kernel

private theorem node60 : survives 12 ⟨3124999,[3124999,196249,49957,997,397],3,34⟩ = false := by decide +kernel

private theorem node61 : survives 12 ⟨1249999,[1249999,196249,49957,997,397],2,33⟩ = false := by decide +kernel

private theorem node62 : survives 12 ⟨4999999,[4999999,196249,49957,997,397],0,33⟩ = false := by decide +kernel

private theorem node63 : survives 13 ⟨196249,[196249,49957,997,397],6,26⟩ = false := by
  have row : children ⟨196249,[196249,49957,997,397],6,26⟩ = [⟨3924979,[3924979,49957,997,397],4,27⟩,⟨1569991,[1569991,49957,997,397],3,26⟩,⟨2497849,[2497849,196249,997,397],5,28⟩,⟨999139,[999139,196249,997,397],4,27⟩,⟨1246249,[1246249,196249,49957,397],5,30⟩,⟨4984999,[4984999,196249,49957,397],3,30⟩,⟨4962499,[4962499,196249,49957,997],4,31⟩,⟨1984999,[1984999,196249,49957,997],3,30⟩,⟨793999,[793999,196249,49957,997],2,29⟩,⟨3175999,[3175999,196249,49957,997],0,29⟩,⟨3124999,[3124999,196249,49957,997,397],3,34⟩,⟨1249999,[1249999,196249,49957,997,397],2,33⟩,⟨4999999,[4999999,196249,49957,997,397],0,33⟩] := by decide +kernel
  have terminal : decide ((⟨196249,[196249,49957,997,397],6,26⟩ : State).num = (⟨196249,[196249,49957,997,397],6,26⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node34,node35,node36,node44,node54,node55,node56,node57,node58,node59,node60,node61,node62,Bool.false_or]

private theorem node64 : survives 13 ⟨784999,[784999,49957,997,397],4,26⟩ = false := by decide +kernel

private theorem node65 : survives 13 ⟨199999,[199999,49957,997,397,157],1,27⟩ = false := by decide +kernel

private theorem node66 : survives 14 ⟨49957,[49957,997,397,157],7,22⟩ = false := by
  have row : children ⟨49957,[49957,997,397,157],7,22⟩ = [⟨999139,[999139,997,397,157],5,23⟩,⟨199399,[199399,49957,397,157],4,24⟩,⟨793999,[793999,49957,997,157],3,25⟩,⟨317599,[317599,49957,997,157],2,24⟩,⟨196249,[196249,49957,997,397],6,26⟩,⟨784999,[784999,49957,997,397],4,26⟩,⟨199999,[199999,49957,997,397,157],1,27⟩] := by decide +kernel
  have terminal : decide ((⟨49957,[49957,997,397,157],7,22⟩ : State).num = (⟨49957,[49957,997,397,157],7,22⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node30,node31,node32,node33,node63,node64,node65,Bool.false_or]

private theorem node67 : survives 14 ⟨199831,[199831,997,397,157],5,22⟩ = false := by decide +kernel

private theorem node68 : survives 14 ⟨199399,[199399,24979,397,157],5,24⟩ = false := by decide +kernel

private theorem node69 : survives 14 ⟨79399,[79399,24979,997,157],5,24⟩ = false := by decide +kernel

private theorem node70 : survives 14 ⟨317599,[317599,24979,997,157],3,24⟩ = false := by decide +kernel

private theorem node71 : survives 14 ⟨196249,[196249,24979,997,397],7,26⟩ = false := by decide +kernel

private theorem node72 : survives 14 ⟨49999,[49999,24979,997,397,157],4,27⟩ = false := by decide +kernel

private theorem node73 : survives 14 ⟨199999,[199999,24979,997,397,157],2,27⟩ = false := by decide +kernel

private theorem node74 : survives 14 ⟨79999,[79999,24979,997,397,157],1,26⟩ = false := by decide +kernel

private theorem node75 : survives 15 ⟨24979,[24979,997,397,157],8,22⟩ = false := by
  have row : children ⟨24979,[24979,997,397,157],8,22⟩ = [⟨49957,[49957,997,397,157],7,22⟩,⟨199831,[199831,997,397,157],5,22⟩,⟨199399,[199399,24979,397,157],5,24⟩,⟨79399,[79399,24979,997,157],5,24⟩,⟨317599,[317599,24979,997,157],3,24⟩,⟨196249,[196249,24979,997,397],7,26⟩,⟨49999,[49999,24979,997,397,157],4,27⟩,⟨199999,[199999,24979,997,397,157],2,27⟩,⟨79999,[79999,24979,997,397,157],1,26⟩] := by decide +kernel
  have terminal : decide ((⟨24979,[24979,997,397,157],8,22⟩ : State).num = (⟨24979,[24979,997,397,157],8,22⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node66,node67,node68,node69,node70,node71,node72,node73,node74,Bool.false_or]

private theorem node76 : survives 15 ⟨99919,[99919,997,397,157],6,22⟩ = false := by decide +kernel

private theorem node77 : survives 15 ⟨159871,[159871,997,397,157],3,21⟩ = false := by decide +kernel

private theorem node78 : survives 13 ⟨4995919,[4995919,19939,397,157],3,25⟩ = false := by decide +kernel

private theorem node79 : survives 13 ⟨19983679,[19983679,19939,397,157],1,25⟩ = false := by decide +kernel

private theorem node80 : survives 13 ⟨25043383,[25043383,62449,397],4,24⟩ = false := by decide +kernel

private theorem node81 : survives 13 ⟨24923749,[24923749,62449,397,157],6,28⟩ = false := by decide +kernel

private theorem node82 : survives 13 ⟨3987799,[3987799,62449,397,157],4,26⟩ = false := by decide +kernel

private theorem node83 : survives 13 ⟨12465799,[12465799,62449,19939],4,26⟩ = false := by decide +kernel

private theorem node84 : survives 13 ⟨7978111,[7978111,62449,19939],0,24⟩ = false := by decide +kernel

private theorem node85 : survives 13 ⟨12406249,[12406249,62449,19939,157],6,30⟩ = false := by decide +kernel

private theorem node86 : survives 11 ⟨124897999,[124897999,9924997,19939,157],0,32⟩ = false := by decide +kernel

private theorem node87 : survives 11 ⟨250433839,[250433839,9924997,62449],0,30⟩ = false := by decide +kernel

private theorem node88 : survives 11 ⟨99694999,[99694999,9924997,62449,157],1,33⟩ = false := by decide +kernel

private theorem node89 : survives 11 ⟨122656249,[122656249,9924997,62449,19939],3,37⟩ = false := by decide +kernel

private theorem node90 : survives 11 ⟨195312499,[195312499,9924997,62449,19939,157],2,40⟩ = false := by decide +kernel

private theorem node91 : survives 11 ⟨78124999,[78124999,9924997,62449,19939,157],1,39⟩ = false := by decide +kernel

private theorem node92 : survives 12 ⟨9924997,[9924997,62449,19939,157],4,29⟩ = false := by
  have row : children ⟨9924997,[9924997,62449,19939,157],4,29⟩ = [⟨124897999,[124897999,9924997,19939,157],0,32⟩,⟨250433839,[250433839,9924997,62449],0,30⟩,⟨99694999,[99694999,9924997,62449,157],1,33⟩,⟨122656249,[122656249,9924997,62449,19939],3,37⟩,⟨195312499,[195312499,9924997,62449,19939,157],2,40⟩,⟨78124999,[78124999,9924997,62449,19939,157],1,39⟩] := by decide +kernel
  have terminal : decide ((⟨9924997,[9924997,62449,19939,157],4,29⟩ : State).num = (⟨9924997,[9924997,62449,19939,157],4,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node86,node87,node88,node89,node90,node91,Bool.false_or]

private theorem node93 : survives 12 ⟨39699991,[39699991,62449,19939,157],2,29⟩ = false := by decide +kernel

private theorem node94 : survives 12 ⟨31224499,[31224499,4962499,19939,157],3,32⟩ = false := by decide +kernel

private theorem node95 : survives 12 ⟨25043383,[25043383,4962499,62449],2,29⟩ = false := by decide +kernel

private theorem node96 : survives 12 ⟨24923749,[24923749,4962499,62449,157],4,33⟩ = false := by decide +kernel

private theorem node97 : survives 12 ⟨49062499,[49062499,4962499,62449,19939],3,36⟩ = false := by decide +kernel

private theorem node98 : survives 12 ⟨12499999,[12499999,4962499,62449,19939,157],0,37⟩ = false := by decide +kernel

private theorem node99 : survives 13 ⟨4962499,[4962499,62449,19939,157],5,29⟩ = false := by
  have row : children ⟨4962499,[4962499,62449,19939,157],5,29⟩ = [⟨9924997,[9924997,62449,19939,157],4,29⟩,⟨39699991,[39699991,62449,19939,157],2,29⟩,⟨31224499,[31224499,4962499,19939,157],3,32⟩,⟨25043383,[25043383,4962499,62449],2,29⟩,⟨24923749,[24923749,4962499,62449,157],4,33⟩,⟨49062499,[49062499,4962499,62449,19939],3,36⟩,⟨12499999,[12499999,4962499,62449,19939,157],0,37⟩] := by decide +kernel
  have terminal : decide ((⟨4962499,[4962499,62449,19939,157],5,29⟩ : State).num = (⟨4962499,[4962499,62449,19939,157],5,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node92,node93,node94,node95,node96,node97,node98,Bool.false_or]

private theorem node100 : survives 13 ⟨3175999,[3175999,62449,19939,157],1,27⟩ = false := by decide +kernel

private theorem node101 : survives 13 ⟨7849999,[7849999,62449,19939,397],3,29⟩ = false := by decide +kernel

private theorem node102 : survives 12 ⟨31224499,[31224499,7812499,19939,397,157],3,36⟩ = false := by decide +kernel

private theorem node103 : survives 12 ⟨25043383,[25043383,7812499,62449,397],2,33⟩ = false := by decide +kernel

private theorem node104 : survives 12 ⟨24923749,[24923749,7812499,62449,397,157],4,37⟩ = false := by decide +kernel

private theorem node105 : survives 12 ⟨31164499,[31164499,7812499,62449,19939],3,36⟩ = false := by decide +kernel

private theorem node106 : survives 12 ⟨12465799,[12465799,7812499,62449,19939],2,35⟩ = false := by decide +kernel

private theorem node107 : survives 12 ⟨12406249,[12406249,7812499,62449,19939,157],4,39⟩ = false := by decide +kernel

private theorem node108 : survives 12 ⟨7849999,[7849999,7812499,62449,19939,397],1,38⟩ = false := by decide +kernel

private theorem node109 : survives 12 ⟨12499999,[12499999,7812499,62449,19939,397,157],0,41⟩ = false := by decide +kernel

private theorem node110 : survives 13 ⟨7812499,[7812499,62449,19939,397,157],5,33⟩ = false := by
  have row : children ⟨7812499,[7812499,62449,19939,397,157],5,33⟩ = [⟨31224499,[31224499,7812499,19939,397,157],3,36⟩,⟨25043383,[25043383,7812499,62449,397],2,33⟩,⟨24923749,[24923749,7812499,62449,397,157],4,37⟩,⟨31164499,[31164499,7812499,62449,19939],3,36⟩,⟨12465799,[12465799,7812499,62449,19939],2,35⟩,⟨12406249,[12406249,7812499,62449,19939,157],4,39⟩,⟨7849999,[7849999,7812499,62449,19939,397],1,38⟩,⟨12499999,[12499999,7812499,62449,19939,397,157],0,41⟩] := by decide +kernel
  have terminal : decide ((⟨7812499,[7812499,62449,19939,397,157],5,33⟩ : State).num = (⟨7812499,[7812499,62449,19939,397,157],5,33⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node102,node103,node104,node105,node106,node107,node108,node109,Bool.false_or]

private theorem node111 : survives 13 ⟨12499999,[12499999,62449,19939,397,157],2,32⟩ = false := by decide +kernel

private theorem node112 : survives 13 ⟨4999999,[4999999,62449,19939,397,157],1,31⟩ = false := by decide +kernel

private theorem node113 : survives 14 ⟨62449,[62449,19939,397,157],7,24⟩ = false := by
  have row : children ⟨62449,[62449,19939,397,157],7,24⟩ = [⟨4995919,[4995919,19939,397,157],3,25⟩,⟨19983679,[19983679,19939,397,157],1,25⟩,⟨25043383,[25043383,62449,397],4,24⟩,⟨24923749,[24923749,62449,397,157],6,28⟩,⟨3987799,[3987799,62449,397,157],4,26⟩,⟨12465799,[12465799,62449,19939],4,26⟩,⟨7978111,[7978111,62449,19939],0,24⟩,⟨12406249,[12406249,62449,19939,157],6,30⟩,⟨4962499,[4962499,62449,19939,157],5,29⟩,⟨3175999,[3175999,62449,19939,157],1,27⟩,⟨7849999,[7849999,62449,19939,397],3,29⟩,⟨7812499,[7812499,62449,19939,397,157],5,33⟩,⟨12499999,[12499999,62449,19939,397,157],2,32⟩,⟨4999999,[4999999,62449,19939,397,157],1,31⟩] := by decide +kernel
  have terminal : decide ((⟨62449,[62449,19939,397,157],7,24⟩ : State).num = (⟨62449,[62449,19939,397,157],7,24⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node78,node79,node80,node81,node82,node83,node84,node85,node99,node100,node101,node110,node111,node112,Bool.false_or]

private theorem node114 : survives 14 ⟨99919,[99919,19939,397,157],4,23⟩ = false := by decide +kernel

private theorem node115 : survives 14 ⟨159871,[159871,19939,397,157],1,22⟩ = false := by decide +kernel

private theorem node116 : survives 14 ⟨79399,[79399,19939,1249,157],5,24⟩ = false := by decide +kernel

private theorem node117 : survives 14 ⟨317599,[317599,19939,1249,157],3,24⟩ = false := by decide +kernel

private theorem node118 : survives 14 ⟨508159,[508159,19939,1249,157],0,23⟩ = false := by decide +kernel

private theorem node119 : survives 14 ⟨196249,[196249,19939,1249,397],7,26⟩ = false := by decide +kernel

private theorem node120 : survives 14 ⟨199999,[199999,19939,1249,397,157],2,27⟩ = false := by decide +kernel

private theorem node121 : survives 14 ⟨79999,[79999,19939,1249,397,157],1,26⟩ = false := by decide +kernel

private theorem node122 : survives 15 ⟨19939,[19939,1249,397,157],8,22⟩ = false := by
  have row : children ⟨19939,[19939,1249,397,157],8,22⟩ = [⟨62449,[62449,19939,397,157],7,24⟩,⟨99919,[99919,19939,397,157],4,23⟩,⟨159871,[159871,19939,397,157],1,22⟩,⟨79399,[79399,19939,1249,157],5,24⟩,⟨317599,[317599,19939,1249,157],3,24⟩,⟨508159,[508159,19939,1249,157],0,23⟩,⟨196249,[196249,19939,1249,397],7,26⟩,⟨199999,[199999,19939,1249,397,157],2,27⟩,⟨79999,[79999,19939,1249,397,157],1,26⟩] := by decide +kernel
  have terminal : decide ((⟨19939,[19939,1249,397,157],8,22⟩ : State).num = (⟨19939,[19939,1249,397,157],8,22⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node113,node114,node115,node116,node117,node118,node119,node120,node121,Bool.false_or]

private theorem node123 : survives 15 ⟨79399,[79399,1249,997,157],7,23⟩ = false := by decide +kernel

private theorem node124 : survives 13 ⟨99919,[99919,62497,997,397,157],4,28⟩ = false := by decide +kernel

private theorem node125 : survives 13 ⟨159871,[159871,62497,997,397,157],1,27⟩ = false := by decide +kernel

private theorem node126 : survives 13 ⟨199399,[199399,62497,1249,397,157],5,29⟩ = false := by decide +kernel

private theorem node127 : survives 13 ⟨79399,[79399,62497,1249,997,157],5,29⟩ = false := by decide +kernel

private theorem node128 : survives 13 ⟨317599,[317599,62497,1249,997,157],3,29⟩ = false := by decide +kernel

private theorem node129 : survives 13 ⟨196249,[196249,62497,1249,997,397],7,31⟩ = false := by decide +kernel

private theorem node130 : survives 13 ⟨199999,[199999,62497,1249,997,397,157],2,32⟩ = false := by decide +kernel

private theorem node131 : survives 13 ⟨79999,[79999,62497,1249,997,397,157],1,31⟩ = false := by decide +kernel

private theorem node132 : survives 14 ⟨62497,[62497,1249,997,397,157],8,27⟩ = false := by
  have row : children ⟨62497,[62497,1249,997,397,157],8,27⟩ = [⟨99919,[99919,62497,997,397,157],4,28⟩,⟨159871,[159871,62497,997,397,157],1,27⟩,⟨199399,[199399,62497,1249,397,157],5,29⟩,⟨79399,[79399,62497,1249,997,157],5,29⟩,⟨317599,[317599,62497,1249,997,157],3,29⟩,⟨196249,[196249,62497,1249,997,397],7,31⟩,⟨199999,[199999,62497,1249,997,397,157],2,32⟩,⟨79999,[79999,62497,1249,997,397,157],1,31⟩] := by decide +kernel
  have terminal : decide ((⟨62497,[62497,1249,997,397,157],8,27⟩ : State).num = (⟨62497,[62497,1249,997,397,157],8,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node124,node125,node126,node127,node128,node129,node130,node131,Bool.false_or]

private theorem node133 : survives 12 ⟨199399,[199399,124897,31249,397,157],4,31⟩ = false := by decide +kernel

private theorem node134 : survives 12 ⟨317599,[317599,124897,31249,997,157],2,31⟩ = false := by decide +kernel

private theorem node135 : survives 11 ⟨1246249,[1246249,196249,124897,31249,397],5,37⟩ = false := by decide +kernel

private theorem node136 : survives 11 ⟨199399,[199399,196249,124897,31249,397],3,35⟩ = false := by decide +kernel

private theorem node137 : survives 11 ⟨793999,[793999,196249,124897,31249,997],2,36⟩ = false := by decide +kernel

private theorem node138 : survives 11 ⟨317599,[317599,196249,124897,31249,997],1,35⟩ = false := by decide +kernel

private theorem node139 : survives 11 ⟨1249999,[1249999,196249,124897,31249,997,397],2,40⟩ = false := by decide +kernel

private theorem node140 : survives 11 ⟨199999,[199999,196249,124897,31249,997,397],0,38⟩ = false := by decide +kernel

private theorem node141 : survives 12 ⟨196249,[196249,124897,31249,997,397],6,33⟩ = false := by
  have row : children ⟨196249,[196249,124897,31249,997,397],6,33⟩ = [⟨1246249,[1246249,196249,124897,31249,397],5,37⟩,⟨199399,[199399,196249,124897,31249,397],3,35⟩,⟨793999,[793999,196249,124897,31249,997],2,36⟩,⟨317599,[317599,196249,124897,31249,997],1,35⟩,⟨1249999,[1249999,196249,124897,31249,997,397],2,40⟩,⟨199999,[199999,196249,124897,31249,997,397],0,38⟩] := by decide +kernel
  have terminal : decide ((⟨196249,[196249,124897,31249,997,397],6,33⟩ : State).num = (⟨196249,[196249,124897,31249,997,397],6,33⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node135,node136,node137,node138,node139,node140,Bool.false_or]

private theorem node142 : survives 12 ⟨199999,[199999,124897,31249,997,397,157],1,34⟩ = false := by decide +kernel

private theorem node143 : survives 13 ⟨124897,[124897,31249,997,397,157],7,29⟩ = false := by
  have row : children ⟨124897,[124897,31249,997,397,157],7,29⟩ = [⟨199399,[199399,124897,31249,397,157],4,31⟩,⟨317599,[317599,124897,31249,997,157],2,31⟩,⟨196249,[196249,124897,31249,997,397],6,33⟩,⟨199999,[199999,124897,31249,997,397,157],1,34⟩] := by decide +kernel
  have terminal : decide ((⟨124897,[124897,31249,997,397,157],7,29⟩ : State).num = (⟨124897,[124897,31249,997,397,157],7,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node133,node134,node141,node142,Bool.false_or]

private theorem node144 : survives 12 ⟨1249939,[1249939,62449,997,397,157],5,30⟩ = false := by decide +kernel

private theorem node145 : survives 12 ⟨1248979,[1248979,62497,997,397,157],5,30⟩ = false := by decide +kernel

private theorem node146 : survives 12 ⟨499591,[499591,62497,997,397,157],4,29⟩ = false := by decide +kernel

private theorem node147 : survives 11 ⟨1249939,[1249939,1246249,62449,397,157],4,34⟩ = false := by decide +kernel

private theorem node148 : survives 11 ⟨1248979,[1248979,1246249,62497,397,157],4,34⟩ = false := by decide +kernel

private theorem node149 : survives 11 ⟨1246579,[1246579,1246249,62497,62449],4,34⟩ = false := by decide +kernel

private theorem node150 : survives 11 ⟨1984999,[1984999,1246249,62497,62449,157],3,37⟩ = false := by decide +kernel

private theorem node151 : survives 11 ⟨3175999,[3175999,1246249,62497,62449,157],0,36⟩ = false := by decide +kernel

private theorem node152 : survives 11 ⟨3139999,[3139999,1246249,62497,62449,397],1,37⟩ = false := by decide +kernel

private theorem node153 : survives 11 ⟨1255999,[1255999,1246249,62497,62449,397],0,36⟩ = false := by decide +kernel

private theorem node154 : survives 11 ⟨3124999,[3124999,1246249,62497,62449,397,157],3,41⟩ = false := by decide +kernel

private theorem node155 : survives 11 ⟨1249999,[1249999,1246249,62497,62449,397,157],2,40⟩ = false := by decide +kernel

private theorem node156 : survives 12 ⟨1246249,[1246249,62497,62449,397,157],6,33⟩ = false := by
  have row : children ⟨1246249,[1246249,62497,62449,397,157],6,33⟩ = [⟨1249939,[1249939,1246249,62449,397,157],4,34⟩,⟨1248979,[1248979,1246249,62497,397,157],4,34⟩,⟨1246579,[1246579,1246249,62497,62449],4,34⟩,⟨1984999,[1984999,1246249,62497,62449,157],3,37⟩,⟨3175999,[3175999,1246249,62497,62449,157],0,36⟩,⟨3139999,[3139999,1246249,62497,62449,397],1,37⟩,⟨1255999,[1255999,1246249,62497,62449,397],0,36⟩,⟨3124999,[3124999,1246249,62497,62449,397,157],3,41⟩,⟨1249999,[1249999,1246249,62497,62449,397,157],2,40⟩] := by decide +kernel
  have terminal : decide ((⟨1246249,[1246249,62497,62449,397,157],6,33⟩ : State).num = (⟨1246249,[1246249,62497,62449,397,157],6,33⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node147,node148,node149,node150,node151,node152,node153,node154,node155,Bool.false_or]

private theorem node157 : survives 12 ⟨1246579,[1246579,62497,62449,997],5,30⟩ = false := by decide +kernel

private theorem node158 : survives 12 ⟨1984999,[1984999,62497,62449,997,157],4,33⟩ = false := by decide +kernel

private theorem node159 : survives 12 ⟨793999,[793999,62497,62449,997,157],3,32⟩ = false := by decide +kernel

private theorem node160 : survives 12 ⟨3175999,[3175999,62497,62449,997,157],1,32⟩ = false := by decide +kernel

private theorem node161 : survives 12 ⟨784999,[784999,62497,62449,997,397],4,33⟩ = false := by decide +kernel

private theorem node162 : survives 12 ⟨3139999,[3139999,62497,62449,997,397],2,33⟩ = false := by decide +kernel

private theorem node163 : survives 12 ⟨1255999,[1255999,62497,62449,997,397],1,32⟩ = false := by decide +kernel

private theorem node164 : survives 12 ⟨3124999,[3124999,62497,62449,997,397,157],4,37⟩ = false := by decide +kernel

private theorem node165 : survives 12 ⟨1249999,[1249999,62497,62449,997,397,157],3,36⟩ = false := by decide +kernel

private theorem node166 : survives 13 ⟨62497,[62497,62449,997,397,157],7,29⟩ = false := by
  have row : children ⟨62497,[62497,62449,997,397,157],7,29⟩ = [⟨1249939,[1249939,62449,997,397,157],5,30⟩,⟨1248979,[1248979,62497,997,397,157],5,30⟩,⟨499591,[499591,62497,997,397,157],4,29⟩,⟨1246249,[1246249,62497,62449,397,157],6,33⟩,⟨1246579,[1246579,62497,62449,997],5,30⟩,⟨1984999,[1984999,62497,62449,997,157],4,33⟩,⟨793999,[793999,62497,62449,997,157],3,32⟩,⟨3175999,[3175999,62497,62449,997,157],1,32⟩,⟨784999,[784999,62497,62449,997,397],4,33⟩,⟨3139999,[3139999,62497,62449,997,397],2,33⟩,⟨1255999,[1255999,62497,62449,997,397],1,32⟩,⟨3124999,[3124999,62497,62449,997,397,157],4,37⟩,⟨1249999,[1249999,62497,62449,997,397,157],3,36⟩] := by decide +kernel
  have terminal : decide ((⟨62497,[62497,62449,997,397,157],7,29⟩ : State).num = (⟨62497,[62497,62449,997,397,157],7,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node144,node145,node146,node156,node157,node158,node159,node160,node161,node162,node163,node164,node165,Bool.false_or]

private theorem node167 : survives 13 ⟨199399,[199399,62449,31249,397,157],5,31⟩ = false := by decide +kernel

private theorem node168 : survives 13 ⟨79399,[79399,62449,31249,997,157],5,31⟩ = false := by decide +kernel

private theorem node169 : survives 13 ⟨317599,[317599,62449,31249,997,157],3,31⟩ = false := by decide +kernel

private theorem node170 : survives 13 ⟨196249,[196249,62449,31249,997,397],7,33⟩ = false := by decide +kernel

private theorem node171 : survives 13 ⟨199999,[199999,62449,31249,997,397,157],2,34⟩ = false := by decide +kernel

private theorem node172 : survives 13 ⟨79999,[79999,62449,31249,997,397,157],1,33⟩ = false := by decide +kernel

private theorem node173 : survives 14 ⟨62449,[62449,31249,997,397,157],8,29⟩ = false := by
  have row : children ⟨62449,[62449,31249,997,397,157],8,29⟩ = [⟨124897,[124897,31249,997,397,157],7,29⟩,⟨62497,[62497,62449,997,397,157],7,29⟩,⟨199399,[199399,62449,31249,397,157],5,31⟩,⟨79399,[79399,62449,31249,997,157],5,31⟩,⟨317599,[317599,62449,31249,997,157],3,31⟩,⟨196249,[196249,62449,31249,997,397],7,33⟩,⟨199999,[199999,62449,31249,997,397,157],2,34⟩,⟨79999,[79999,62449,31249,997,397,157],1,33⟩] := by decide +kernel
  have terminal : decide ((⟨62449,[62449,31249,997,397,157],8,29⟩ : State).num = (⟨62449,[62449,31249,997,397,157],8,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node143,node166,node167,node168,node169,node170,node171,node172,Bool.false_or]

private theorem node174 : survives 14 ⟨99919,[99919,31249,997,397,157],5,28⟩ = false := by decide +kernel

private theorem node175 : survives 14 ⟨159871,[159871,31249,997,397,157],2,27⟩ = false := by decide +kernel

private theorem node176 : survives 14 ⟨199399,[199399,31249,1249,397,157],6,29⟩ = false := by decide +kernel

private theorem node177 : survives 14 ⟨79399,[79399,31249,1249,997,157],6,29⟩ = false := by decide +kernel

private theorem node178 : survives 14 ⟨203263,[203263,31249,1249,997,157],0,27⟩ = false := by decide +kernel

private theorem node179 : survives 14 ⟨196249,[196249,31249,1249,997,397],8,31⟩ = false := by decide +kernel

private theorem node180 : survives 14 ⟨49999,[49999,31249,1249,997,397,157],5,32⟩ = false := by decide +kernel

private theorem node181 : survives 14 ⟨199999,[199999,31249,1249,997,397,157],3,32⟩ = false := by decide +kernel

private theorem node182 : survives 14 ⟨79999,[79999,31249,1249,997,397,157],2,31⟩ = false := by decide +kernel

private theorem node183 : survives 15 ⟨31249,[31249,1249,997,397,157],9,27⟩ = false := by
  have row : children ⟨31249,[31249,1249,997,397,157],9,27⟩ = [⟨62497,[62497,1249,997,397,157],8,27⟩,⟨62449,[62449,31249,997,397,157],8,29⟩,⟨99919,[99919,31249,997,397,157],5,28⟩,⟨159871,[159871,31249,997,397,157],2,27⟩,⟨199399,[199399,31249,1249,397,157],6,29⟩,⟨79399,[79399,31249,1249,997,157],6,29⟩,⟨203263,[203263,31249,1249,997,157],0,27⟩,⟨196249,[196249,31249,1249,997,397],8,31⟩,⟨49999,[49999,31249,1249,997,397,157],5,32⟩,⟨199999,[199999,31249,1249,997,397,157],3,32⟩,⟨79999,[79999,31249,1249,997,397,157],2,31⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,1249,997,397,157],9,27⟩ : State).num = (⟨31249,[31249,1249,997,397,157],9,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node132,node173,node174,node175,node176,node177,node178,node179,node180,node181,node182,Bool.false_or]

private theorem node184 : survives 15 ⟨49999,[49999,1249,997,397,157],6,26⟩ = false := by decide +kernel

private theorem node185 : survives 15 ⟨79999,[79999,1249,997,397,157],3,25⟩ = false := by decide +kernel

private theorem node186 : survives 16 ⟨1249,[1249,997,397,157],10,21⟩ = false := by
  have row : children ⟨1249,[1249,997,397,157],10,21⟩ = [⟨62449,[62449,997,397,157],9,23⟩,⟨24979,[24979,997,397,157],8,22⟩,⟨99919,[99919,997,397,157],6,22⟩,⟨159871,[159871,997,397,157],3,21⟩,⟨19939,[19939,1249,397,157],8,22⟩,⟨79399,[79399,1249,997,157],7,23⟩,⟨31249,[31249,1249,997,397,157],9,27⟩,⟨49999,[49999,1249,997,397,157],6,26⟩,⟨79999,[79999,1249,997,397,157],3,25⟩] := by decide +kernel
  have terminal : decide ((⟨1249,[1249,997,397,157],10,21⟩ : State).num = (⟨1249,[1249,997,397,157],10,21⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node29,node75,node76,node77,node122,node123,node183,node184,node185,Bool.false_or]

private theorem node187 : survives 16 ⟨4999,[4999,997,397,157],8,21⟩ = false := by decide +kernel

private theorem node188 : survives 16 ⟨1999,[1999,997,397,157],7,20⟩ = false := by decide +kernel

private theorem node189 : survives 16 ⟨1279,[1279,997,397,157],3,18⟩ = false := by decide +kernel

private theorem node190 : survives 16 ⟨12799,[12799,997,397,157],2,19⟩ = false := by decide +kernel

private theorem node191 : survives 16 ⟨5119,[5119,997,397,157],1,18⟩ = false := by decide +kernel

private theorem node192 : survives 17 ⟨997,[997,397,157],11,17⟩ = false := by
  have row : children ⟨997,[997,397,157],11,17⟩ = [⟨1993,[1993,397,157],10,17⟩,⟨12703,[12703,997,157],6,17⟩,⟨5023,[5023,997,397],6,17⟩,⟨1249,[1249,997,397,157],10,21⟩,⟨4999,[4999,997,397,157],8,21⟩,⟨1999,[1999,997,397,157],7,20⟩,⟨1279,[1279,997,397,157],3,18⟩,⟨12799,[12799,997,397,157],2,19⟩,⟨5119,[5119,997,397,157],1,18⟩] := by decide +kernel
  have terminal : decide ((⟨997,[997,397,157],11,17⟩ : State).num = (⟨997,[997,397,157],11,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node26,node27,node28,node186,node187,node188,node189,node190,node191,Bool.false_or]

private theorem node193 : survives 17 ⟨5023,[5023,499,397],7,17⟩ = false := by decide +kernel

private theorem node194 : survives 17 ⟨1249,[1249,499,397,157],11,21⟩ = false := by decide +kernel

private theorem node195 : survives 17 ⟨4999,[4999,499,397,157],9,21⟩ = false := by decide +kernel

private theorem node196 : survives 17 ⟨1999,[1999,499,397,157],8,20⟩ = false := by decide +kernel

private theorem node197 : survives 17 ⟨1279,[1279,499,397,157],4,18⟩ = false := by decide +kernel

private theorem node198 : survives 17 ⟨5119,[5119,499,397,157],2,18⟩ = false := by decide +kernel

private theorem node199 : survives 18 ⟨499,[499,397,157],12,17⟩ = false := by
  have row : children ⟨499,[499,397,157],12,17⟩ = [⟨997,[997,397,157],11,17⟩,⟨5023,[5023,499,397],7,17⟩,⟨1249,[1249,499,397,157],11,21⟩,⟨4999,[4999,499,397,157],9,21⟩,⟨1999,[1999,499,397,157],8,20⟩,⟨1279,[1279,499,397,157],4,18⟩,⟨5119,[5119,499,397,157],2,18⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,397,157],12,17⟩ : State).num = (⟨499,[499,397,157],12,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node192,node193,node194,node195,node196,node197,node198,Bool.false_or]

private theorem node200 : survives 18 ⟨1999,[1999,397,157],10,17⟩ = false := by decide +kernel

private theorem node201 : survives 18 ⟨1279,[1279,397,157],6,15⟩ = false := by decide +kernel

private theorem node202 : survives 19 ⟨397,[397,157],14,14⟩ = false := by
  have row : children ⟨397,[397,157],14,14⟩ = [⟨1249,[1249,397,157],13,18⟩,⟨499,[499,397,157],12,17⟩,⟨1999,[1999,397,157],10,17⟩,⟨1279,[1279,397,157],6,15⟩] := by decide +kernel
  have terminal : decide ((⟨397,[397,157],14,14⟩ : State).num = (⟨397,[397,157],14,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node19,node199,node200,node201,Bool.false_or]

private theorem node203 : survives 18 ⟨2503,[2503,199],11,14⟩ = false := by decide +kernel

private theorem node204 : survives 17 ⟨12703,[12703,313],8,14⟩ = false := by decide +kernel

private theorem node205 : survives 17 ⟨15649,[15649,397],12,16⟩ = false := by decide +kernel

private theorem node206 : survives 16 ⟨20023,[20023,397],7,14⟩ = false := by decide +kernel

private theorem node207 : survives 16 ⟨12703,[12703,2503],5,14⟩ = false := by decide +kernel

private theorem node208 : survives 16 ⟨31249,[31249,2503,397],9,20⟩ = false := by decide +kernel

private theorem node209 : survives 15 ⟨50059,[50059,4999,397],5,19⟩ = false := by decide +kernel

private theorem node210 : survives 15 ⟨20023,[20023,4999,397],4,18⟩ = false := by decide +kernel

private theorem node211 : survives 15 ⟨79399,[79399,4999,2503],4,20⟩ = false := by decide +kernel

private theorem node212 : survives 15 ⟨12703,[12703,4999,2503],2,18⟩ = false := by decide +kernel

private theorem node213 : survives 14 ⟨62497,[62497,4999,2503,397],5,24⟩ = false := by decide +kernel

private theorem node214 : survives 14 ⟨125149,[125149,31249,4999,397],5,26⟩ = false := by decide +kernel

private theorem node215 : survives 14 ⟨50059,[50059,31249,4999,397],4,25⟩ = false := by decide +kernel

private theorem node216 : survives 14 ⟨79399,[79399,31249,4999,2503],3,26⟩ = false := by decide +kernel

private theorem node217 : survives 14 ⟨49999,[49999,31249,4999,2503,397],2,29⟩ = false := by decide +kernel

private theorem node218 : survives 15 ⟨31249,[31249,4999,2503,397],6,24⟩ = false := by
  have row : children ⟨31249,[31249,4999,2503,397],6,24⟩ = [⟨62497,[62497,4999,2503,397],5,24⟩,⟨125149,[125149,31249,4999,397],5,26⟩,⟨50059,[50059,31249,4999,397],4,25⟩,⟨79399,[79399,31249,4999,2503],3,26⟩,⟨49999,[49999,31249,4999,2503,397],2,29⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,4999,2503,397],6,24⟩ : State).num = (⟨31249,[31249,4999,2503,397],6,24⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node213,node214,node215,node216,node217,Bool.false_or]

private theorem node219 : survives 15 ⟨49999,[49999,4999,2503,397],3,23⟩ = false := by decide +kernel

private theorem node220 : survives 15 ⟨79999,[79999,4999,2503,397],0,22⟩ = false := by decide +kernel

private theorem node221 : survives 16 ⟨4999,[4999,2503,397],7,18⟩ = false := by
  have row : children ⟨4999,[4999,2503,397],7,18⟩ = [⟨50059,[50059,4999,397],5,19⟩,⟨20023,[20023,4999,397],4,18⟩,⟨79399,[79399,4999,2503],4,20⟩,⟨12703,[12703,4999,2503],2,18⟩,⟨31249,[31249,4999,2503,397],6,24⟩,⟨49999,[49999,4999,2503,397],3,23⟩,⟨79999,[79999,4999,2503,397],0,22⟩] := by decide +kernel
  have terminal : decide ((⟨4999,[4999,2503,397],7,18⟩ : State).num = (⟨4999,[4999,2503,397],7,18⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node209,node210,node211,node212,node218,node219,node220,Bool.false_or]

private theorem node222 : survives 16 ⟨12799,[12799,2503,397],1,16⟩ = false := by decide +kernel

private theorem node223 : survives 16 ⟨5119,[5119,2503,397],0,15⟩ = false := by decide +kernel

private theorem node224 : survives 17 ⟨2503,[2503,397],10,14⟩ = false := by
  have row : children ⟨2503,[2503,397],10,14⟩ = [⟨20023,[20023,397],7,14⟩,⟨12703,[12703,2503],5,14⟩,⟨31249,[31249,2503,397],9,20⟩,⟨4999,[4999,2503,397],7,18⟩,⟨12799,[12799,2503,397],1,16⟩,⟨5119,[5119,2503,397],0,15⟩] := by decide +kernel
  have terminal : decide ((⟨2503,[2503,397],10,14⟩ : State).num = (⟨2503,[2503,397],10,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node206,node207,node208,node221,node222,node223,Bool.false_or]

private theorem node225 : survives 17 ⟨4999,[4999,397,313],10,18⟩ = false := by decide +kernel

private theorem node226 : survives 16 ⟨39979,[39979,397,313],7,18⟩ = false := by decide +kernel

private theorem node227 : survives 15 ⟨31981,[31981,397,313],5,17⟩ = false := by decide +kernel

private theorem node228 : survives 15 ⟨31249,[31249,15991,397,313],5,23⟩ = false := by decide +kernel

private theorem node229 : survives 15 ⟨49999,[49999,15991,397,313],2,22⟩ = false := by decide +kernel

private theorem node230 : survives 16 ⟨15991,[15991,397,313],6,17⟩ = false := by
  have row : children ⟨15991,[15991,397,313],6,17⟩ = [⟨31981,[31981,397,313],5,17⟩,⟨31249,[31249,15991,397,313],5,23⟩,⟨49999,[49999,15991,397,313],2,22⟩] := by decide +kernel
  have terminal : decide ((⟨15991,[15991,397,313],6,17⟩ : State).num = (⟨15991,[15991,397,313],6,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node227,node228,node229,Bool.false_or]

private theorem node231 : survives 16 ⟨12703,[12703,1999,313],4,17⟩ = false := by decide +kernel

private theorem node232 : survives 15 ⟨39979,[39979,15649,397],6,20⟩ = false := by decide +kernel

private theorem node233 : survives 14 ⟨31981,[31981,15649,397],4,19⟩ = false := by decide +kernel

private theorem node234 : survives 14 ⟨79399,[79399,15991,15649],2,21⟩ = false := by decide +kernel

private theorem node235 : survives 14 ⟨31249,[31249,15991,15649,397],4,25⟩ = false := by decide +kernel

private theorem node236 : survives 14 ⟨49999,[49999,15991,15649,397],1,24⟩ = false := by decide +kernel

private theorem node237 : survives 15 ⟨15991,[15991,15649,397],5,19⟩ = false := by
  have row : children ⟨15991,[15991,15649,397],5,19⟩ = [⟨31981,[31981,15649,397],4,19⟩,⟨79399,[79399,15991,15649],2,21⟩,⟨31249,[31249,15991,15649,397],4,25⟩,⟨49999,[49999,15991,15649,397],1,24⟩] := by decide +kernel
  have terminal : decide ((⟨15991,[15991,15649,397],5,19⟩ : State).num = (⟨15991,[15991,15649,397],5,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node233,node234,node235,node236,Bool.false_or]

private theorem node238 : survives 15 ⟨31249,[31249,15649,1999,397],7,25⟩ = false := by decide +kernel

private theorem node239 : survives 15 ⟨49999,[49999,15649,1999,397],4,24⟩ = false := by decide +kernel

private theorem node240 : survives 16 ⟨15649,[15649,1999,397],8,19⟩ = false := by
  have row : children ⟨15649,[15649,1999,397],8,19⟩ = [⟨39979,[39979,15649,397],6,20⟩,⟨15991,[15991,15649,397],5,19⟩,⟨31249,[31249,15649,1999,397],7,25⟩,⟨49999,[49999,15649,1999,397],4,24⟩] := by decide +kernel
  have terminal : decide ((⟨15649,[15649,1999,397],8,19⟩ : State).num = (⟨15649,[15649,1999,397],8,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node232,node237,node238,node239,Bool.false_or]

private theorem node241 : survives 16 ⟨40063,[40063,1999,397],2,17⟩ = false := by decide +kernel

private theorem node242 : survives 16 ⟨31249,[31249,1999,397,313],8,23⟩ = false := by decide +kernel

private theorem node243 : survives 16 ⟨49999,[49999,1999,397,313],5,22⟩ = false := by decide +kernel

private theorem node244 : survives 16 ⟨12799,[12799,1999,397,313],0,19⟩ = false := by decide +kernel

private theorem node245 : survives 17 ⟨1999,[1999,397,313],9,17⟩ = false := by
  have row : children ⟨1999,[1999,397,313],9,17⟩ = [⟨39979,[39979,397,313],7,18⟩,⟨15991,[15991,397,313],6,17⟩,⟨12703,[12703,1999,313],4,17⟩,⟨15649,[15649,1999,397],8,19⟩,⟨40063,[40063,1999,397],2,17⟩,⟨31249,[31249,1999,397,313],8,23⟩,⟨49999,[49999,1999,397,313],5,22⟩,⟨12799,[12799,1999,397,313],0,19⟩] := by decide +kernel
  have terminal : decide ((⟨1999,[1999,397,313],9,17⟩ : State).num = (⟨1999,[1999,397,313],9,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node226,node230,node231,node240,node241,node242,node243,node244,Bool.false_or]

private theorem node246 : survives 17 ⟨12799,[12799,397,313],4,16⟩ = false := by decide +kernel

private theorem node247 : survives 17 ⟨5119,[5119,397,313],3,15⟩ = false := by decide +kernel

private theorem node248 : survives 17 ⟨20479,[20479,397,313],1,15⟩ = false := by decide +kernel

private theorem node249 : survives 17 ⟨8191,[8191,397,313],0,14⟩ = false := by decide +kernel

private theorem node250 : survives 18 ⟨397,[397,313],13,14⟩ = false := by
  have row : children ⟨397,[397,313],13,14⟩ = [⟨12703,[12703,313],8,14⟩,⟨15649,[15649,397],12,16⟩,⟨2503,[2503,397],10,14⟩,⟨4999,[4999,397,313],10,18⟩,⟨1999,[1999,397,313],9,17⟩,⟨12799,[12799,397,313],4,16⟩,⟨5119,[5119,397,313],3,15⟩,⟨20479,[20479,397,313],1,15⟩,⟨8191,[8191,397,313],0,14⟩] := by decide +kernel
  have terminal : decide ((⟨397,[397,313],13,14⟩ : State).num = (⟨397,[397,313],13,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node204,node205,node224,node225,node245,node246,node247,node248,node249,Bool.false_or]

private theorem node251 : survives 18 ⟨1249,[1249,313,199],13,18⟩ = false := by decide +kernel

private theorem node252 : survives 15 ⟨39877,[39877,313,199],8,18⟩ = false := by decide +kernel

private theorem node253 : survives 15 ⟨40063,[40063,19939,199],2,18⟩ = false := by decide +kernel

private theorem node254 : survives 15 ⟨39799,[39799,19939,313],6,20⟩ = false := by decide +kernel

private theorem node255 : survives 15 ⟨25471,[25471,19939,313],2,18⟩ = false := by decide +kernel

private theorem node256 : survives 14 ⟨62497,[62497,19939,313,199],7,24⟩ = false := by decide +kernel

private theorem node257 : survives 14 ⟨39877,[39877,31249,313,199],7,24⟩ = false := by decide +kernel

private theorem node258 : survives 14 ⟨40063,[40063,31249,19939,199],1,24⟩ = false := by decide +kernel

private theorem node259 : survives 14 ⟨39799,[39799,31249,19939,313],5,26⟩ = false := by decide +kernel

private theorem node260 : survives 14 ⟨49999,[49999,31249,19939,313,199],4,29⟩ = false := by decide +kernel

private theorem node261 : survives 14 ⟨79999,[79999,31249,19939,313,199],1,28⟩ = false := by decide +kernel

private theorem node262 : survives 15 ⟨31249,[31249,19939,313,199],8,24⟩ = false := by
  have row : children ⟨31249,[31249,19939,313,199],8,24⟩ = [⟨62497,[62497,19939,313,199],7,24⟩,⟨39877,[39877,31249,313,199],7,24⟩,⟨40063,[40063,31249,19939,199],1,24⟩,⟨39799,[39799,31249,19939,313],5,26⟩,⟨49999,[49999,31249,19939,313,199],4,29⟩,⟨79999,[79999,31249,19939,313,199],1,28⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,19939,313,199],8,24⟩ : State).num = (⟨31249,[31249,19939,313,199],8,24⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node256,node257,node258,node259,node260,node261,Bool.false_or]

private theorem node263 : survives 15 ⟨49999,[49999,19939,313,199],5,23⟩ = false := by decide +kernel

private theorem node264 : survives 16 ⟨19939,[19939,313,199],9,18⟩ = false := by
  have row : children ⟨19939,[19939,313,199],9,18⟩ = [⟨39877,[39877,313,199],8,18⟩,⟨40063,[40063,19939,199],2,18⟩,⟨39799,[39799,19939,313],6,20⟩,⟨25471,[25471,19939,313],2,18⟩,⟨31249,[31249,19939,313,199],8,24⟩,⟨49999,[49999,19939,313,199],5,23⟩] := by decide +kernel
  have terminal : decide ((⟨19939,[19939,313,199],9,18⟩ : State).num = (⟨19939,[19939,313,199],9,18⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node252,node253,node254,node255,node262,node263,Bool.false_or]

private theorem node265 : survives 14 ⟨39877,[39877,15649,199],7,20⟩ = false := by decide +kernel

private theorem node266 : survives 14 ⟨39799,[39799,19939,15649],5,22⟩ = false := by decide +kernel

private theorem node267 : survives 14 ⟨25471,[25471,19939,15649],1,20⟩ = false := by decide +kernel

private theorem node268 : survives 13 ⟨62497,[62497,19939,15649,199],6,26⟩ = false := by decide +kernel

private theorem node269 : survives 12 ⟨79753,[79753,31249,15649,199],5,26⟩ = false := by decide +kernel

private theorem node270 : survives 11 ⟨797539,[797539,62497,15649,199],3,27⟩ = false := by decide +kernel

private theorem node271 : survives 11 ⟨312979,[312979,62497,39877,199],3,27⟩ = false := by decide +kernel

private theorem node272 : survives 11 ⟨500767,[500767,62497,39877,199],0,26⟩ = false := by decide +kernel

private theorem node273 : survives 11 ⟨248749,[248749,62497,39877,15649],4,30⟩ = false := by decide +kernel

private theorem node274 : survives 11 ⟨994999,[994999,62497,39877,15649],2,30⟩ = false := by decide +kernel

private theorem node275 : survives 12 ⟨62497,[62497,39877,15649,199],5,26⟩ = false := by
  have row : children ⟨62497,[62497,39877,15649,199],5,26⟩ = [⟨797539,[797539,62497,15649,199],3,27⟩,⟨312979,[312979,62497,39877,199],3,27⟩,⟨500767,[500767,62497,39877,199],0,26⟩,⟨248749,[248749,62497,39877,15649],4,30⟩,⟨994999,[994999,62497,39877,15649],2,30⟩] := by decide +kernel
  have terminal : decide ((⟨62497,[62497,39877,15649,199],5,26⟩ : State).num = (⟨62497,[62497,39877,15649,199],5,26⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node270,node271,node272,node273,node274,Bool.false_or]

private theorem node276 : survives 12 ⟨312979,[312979,39877,31249,199],4,27⟩ = false := by decide +kernel

private theorem node277 : survives 12 ⟨248749,[248749,39877,31249,15649],5,30⟩ = false := by decide +kernel

private theorem node278 : survives 12 ⟨159199,[159199,39877,31249,15649],1,28⟩ = false := by decide +kernel

private theorem node279 : survives 12 ⟨49999,[49999,39877,31249,15649,199],2,31⟩ = false := by decide +kernel

private theorem node280 : survives 12 ⟨199999,[199999,39877,31249,15649,199],0,31⟩ = false := by decide +kernel

private theorem node281 : survives 13 ⟨39877,[39877,31249,15649,199],6,26⟩ = false := by
  have row : children ⟨39877,[39877,31249,15649,199],6,26⟩ = [⟨79753,[79753,31249,15649,199],5,26⟩,⟨62497,[62497,39877,15649,199],5,26⟩,⟨312979,[312979,39877,31249,199],4,27⟩,⟨248749,[248749,39877,31249,15649],5,30⟩,⟨159199,[159199,39877,31249,15649],1,28⟩,⟨49999,[49999,39877,31249,15649,199],2,31⟩,⟨199999,[199999,39877,31249,15649,199],0,31⟩] := by decide +kernel
  have terminal : decide ((⟨39877,[39877,31249,15649,199],6,26⟩ : State).num = (⟨39877,[39877,31249,15649,199],6,26⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node269,node275,node276,node277,node278,node279,node280,Bool.false_or]

private theorem node282 : survives 13 ⟨39799,[39799,31249,19939,15649],4,28⟩ = false := by decide +kernel

private theorem node283 : survives 13 ⟨159199,[159199,31249,19939,15649],2,28⟩ = false := by decide +kernel

private theorem node284 : survives 13 ⟨49999,[49999,31249,19939,15649,199],3,31⟩ = false := by decide +kernel

private theorem node285 : survives 13 ⟨79999,[79999,31249,19939,15649,199],0,30⟩ = false := by decide +kernel

private theorem node286 : survives 14 ⟨31249,[31249,19939,15649,199],7,26⟩ = false := by
  have row : children ⟨31249,[31249,19939,15649,199],7,26⟩ = [⟨62497,[62497,19939,15649,199],6,26⟩,⟨39877,[39877,31249,15649,199],6,26⟩,⟨39799,[39799,31249,19939,15649],4,28⟩,⟨159199,[159199,31249,19939,15649],2,28⟩,⟨49999,[49999,31249,19939,15649,199],3,31⟩,⟨79999,[79999,31249,19939,15649,199],0,30⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,19939,15649,199],7,26⟩ : State).num = (⟨31249,[31249,19939,15649,199],7,26⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node268,node281,node282,node283,node284,node285,Bool.false_or]

private theorem node287 : survives 14 ⟨49999,[49999,19939,15649,199],4,25⟩ = false := by decide +kernel

private theorem node288 : survives 14 ⟨79999,[79999,19939,15649,199],1,24⟩ = false := by decide +kernel

private theorem node289 : survives 15 ⟨19939,[19939,15649,199],8,20⟩ = false := by
  have row : children ⟨19939,[19939,15649,199],8,20⟩ = [⟨39877,[39877,15649,199],7,20⟩,⟨39799,[39799,19939,15649],5,22⟩,⟨25471,[25471,19939,15649],1,20⟩,⟨31249,[31249,19939,15649,199],7,26⟩,⟨49999,[49999,19939,15649,199],4,25⟩,⟨79999,[79999,19939,15649,199],1,24⟩] := by decide +kernel
  have terminal : decide ((⟨19939,[19939,15649,199],8,20⟩ : State).num = (⟨19939,[19939,15649,199],8,20⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node265,node266,node267,node286,node287,node288,Bool.false_or]

private theorem node290 : survives 15 ⟨39799,[39799,15649,997],7,21⟩ = false := by decide +kernel

private theorem node291 : survives 15 ⟨15919,[15919,15649,997],6,20⟩ = false := by decide +kernel

private theorem node292 : survives 15 ⟨25471,[25471,15649,997],3,19⟩ = false := by decide +kernel

private theorem node293 : survives 15 ⟨31249,[31249,15649,997,199],9,25⟩ = false := by decide +kernel

private theorem node294 : survives 15 ⟨49999,[49999,15649,997,199],6,24⟩ = false := by decide +kernel

private theorem node295 : survives 15 ⟨79999,[79999,15649,997,199],3,23⟩ = false := by decide +kernel

private theorem node296 : survives 16 ⟨15649,[15649,997,199],10,19⟩ = false := by
  have row : children ⟨15649,[15649,997,199],10,19⟩ = [⟨19939,[19939,15649,199],8,20⟩,⟨39799,[39799,15649,997],7,21⟩,⟨15919,[15919,15649,997],6,20⟩,⟨25471,[25471,15649,997],3,19⟩,⟨31249,[31249,15649,997,199],9,25⟩,⟨49999,[49999,15649,997,199],6,24⟩,⟨79999,[79999,15649,997,199],3,23⟩] := by decide +kernel
  have terminal : decide ((⟨15649,[15649,997,199],10,19⟩ : State).num = (⟨15649,[15649,997,199],10,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node289,node290,node291,node292,node293,node294,node295,Bool.false_or]

private theorem node297 : survives 16 ⟨40063,[40063,997,199],4,17⟩ = false := by decide +kernel

private theorem node298 : survives 14 ⟨199399,[199399,19897,313],6,21⟩ = false := by decide +kernel

private theorem node299 : survives 14 ⟨40063,[40063,19897,997],2,19⟩ = false := by decide +kernel

private theorem node300 : survives 13 ⟨397939,[397939,31249,997,313],6,26⟩ = false := by decide +kernel

private theorem node301 : survives 13 ⟨636703,[636703,31249,997,313],3,25⟩ = false := by decide +kernel

private theorem node302 : survives 13 ⟨199399,[199399,31249,19897,313],5,27⟩ = false := by decide +kernel

private theorem node303 : survives 12 ⟨782497,[782497,31249,19897,997],6,29⟩ = false := by decide +kernel

private theorem node304 : survives 12 ⟨397939,[397939,391249,31249,997],5,30⟩ = false := by decide +kernel

private theorem node305 : survives 12 ⟨636703,[636703,391249,31249,997],2,29⟩ = false := by decide +kernel

private theorem node306 : survives 13 ⟨391249,[391249,31249,19897,997],7,29⟩ = false := by
  have row : children ⟨391249,[391249,31249,19897,997],7,29⟩ = [⟨782497,[782497,31249,19897,997],6,29⟩,⟨397939,[397939,391249,31249,997],5,30⟩,⟨636703,[636703,391249,31249,997],2,29⟩] := by decide +kernel
  have terminal : decide ((⟨391249,[391249,31249,19897,997],7,29⟩ : State).num = (⟨391249,[391249,31249,19897,997],7,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node303,node304,node305,Bool.false_or]

private theorem node307 : survives 13 ⟨250399,[250399,31249,19897,997],3,27⟩ = false := by decide +kernel

private theorem node308 : survives 13 ⟨199999,[199999,31249,19897,997,313],2,30⟩ = false := by decide +kernel

private theorem node309 : survives 13 ⟨799999,[799999,31249,19897,997,313],0,30⟩ = false := by decide +kernel

private theorem node310 : survives 14 ⟨31249,[31249,19897,997,313],8,25⟩ = false := by
  have row : children ⟨31249,[31249,19897,997,313],8,25⟩ = [⟨397939,[397939,31249,997,313],6,26⟩,⟨636703,[636703,31249,997,313],3,25⟩,⟨199399,[199399,31249,19897,313],5,27⟩,⟨391249,[391249,31249,19897,997],7,29⟩,⟨250399,[250399,31249,19897,997],3,27⟩,⟨199999,[199999,31249,19897,997,313],2,30⟩,⟨799999,[799999,31249,19897,997,313],0,30⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,19897,997,313],8,25⟩ : State).num = (⟨31249,[31249,19897,997,313],8,25⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node300,node301,node302,node306,node307,node308,node309,Bool.false_or]

private theorem node311 : survives 14 ⟨49999,[49999,19897,997,313],5,24⟩ = false := by decide +kernel

private theorem node312 : survives 14 ⟨199999,[199999,19897,997,313],3,24⟩ = false := by decide +kernel

private theorem node313 : survives 14 ⟨79999,[79999,19897,997,313],2,23⟩ = false := by decide +kernel

private theorem node314 : survives 15 ⟨19897,[19897,997,313],9,19⟩ = false := by
  have row : children ⟨19897,[19897,997,313],9,19⟩ = [⟨199399,[199399,19897,313],6,21⟩,⟨40063,[40063,19897,997],2,19⟩,⟨31249,[31249,19897,997,313],8,25⟩,⟨49999,[49999,19897,997,313],5,24⟩,⟨199999,[199999,19897,997,313],3,24⟩,⟨79999,[79999,19897,997,313],2,23⟩] := by decide +kernel
  have terminal : decide ((⟨19897,[19897,997,313],9,19⟩ : State).num = (⟨19897,[19897,997,313],9,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node298,node299,node310,node311,node312,node313,Bool.false_or]

private theorem node315 : survives 12 ⟨638023,[638023,9949,313],3,20⟩ = false := by decide +kernel

private theorem node316 : survives 12 ⟨497449,[497449,79753,313],5,22⟩ = false := by decide +kernel

private theorem node317 : survives 11 ⟨782497,[782497,79753,9949],4,24⟩ = false := by decide +kernel

private theorem node318 : survives 11 ⟨3129991,[3129991,79753,9949],2,24⟩ = false := by decide +kernel

private theorem node319 : survives 11 ⟨638023,[638023,391249,9949],2,24⟩ = false := by decide +kernel

private theorem node320 : survives 11 ⟨3124999,[3124999,391249,79753,9949],2,32⟩ = false := by decide +kernel

private theorem node321 : survives 11 ⟨1249999,[1249999,391249,79753,9949],1,31⟩ = false := by decide +kernel

private theorem node322 : survives 12 ⟨391249,[391249,79753,9949],5,24⟩ = false := by
  have row : children ⟨391249,[391249,79753,9949],5,24⟩ = [⟨782497,[782497,79753,9949],4,24⟩,⟨3129991,[3129991,79753,9949],2,24⟩,⟨638023,[638023,391249,9949],2,24⟩,⟨3124999,[3124999,391249,79753,9949],2,32⟩,⟨1249999,[1249999,391249,79753,9949],1,31⟩] := by decide +kernel
  have terminal : decide ((⟨391249,[391249,79753,9949],5,24⟩ : State).num = (⟨391249,[391249,79753,9949],5,24⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node317,node318,node319,node320,node321,Bool.false_or]

private theorem node323 : survives 12 ⟨1564999,[1564999,79753,9949],3,24⟩ = false := by decide +kernel

private theorem node324 : survives 12 ⟨250399,[250399,79753,9949],1,22⟩ = false := by decide +kernel

private theorem node325 : survives 12 ⟨1249999,[1249999,79753,9949,313],2,27⟩ = false := by decide +kernel

private theorem node326 : survives 13 ⟨79753,[79753,9949,313],6,20⟩ = false := by
  have row : children ⟨79753,[79753,9949,313],6,20⟩ = [⟨638023,[638023,9949,313],3,20⟩,⟨497449,[497449,79753,313],5,22⟩,⟨391249,[391249,79753,9949],5,24⟩,⟨1564999,[1564999,79753,9949],3,24⟩,⟨250399,[250399,79753,9949],1,22⟩,⟨1249999,[1249999,79753,9949,313],2,27⟩] := by decide +kernel
  have terminal : decide ((⟨79753,[79753,9949,313],6,20⟩ : State).num = (⟨79753,[79753,9949,313],6,20⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node315,node316,node322,node323,node324,node325,Bool.false_or]

private theorem node327 : survives 13 ⟨391249,[391249,39877,9949],6,24⟩ = false := by decide +kernel

private theorem node328 : survives 13 ⟨250399,[250399,39877,9949],2,22⟩ = false := by decide +kernel

private theorem node329 : survives 13 ⟨199999,[199999,39877,9949,313],1,25⟩ = false := by decide +kernel

private theorem node330 : survives 13 ⟨79999,[79999,39877,9949,313],0,24⟩ = false := by decide +kernel

private theorem node331 : survives 14 ⟨39877,[39877,9949,313],7,20⟩ = false := by
  have row : children ⟨39877,[39877,9949,313],7,20⟩ = [⟨79753,[79753,9949,313],6,20⟩,⟨391249,[391249,39877,9949],6,24⟩,⟨250399,[250399,39877,9949],2,22⟩,⟨199999,[199999,39877,9949,313],1,25⟩,⟨79999,[79999,39877,9949,313],0,24⟩] := by decide +kernel
  have terminal : decide ((⟨39877,[39877,9949,313],7,20⟩ : State).num = (⟨39877,[39877,9949,313],7,20⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node326,node327,node328,node329,node330,Bool.false_or]

private theorem node332 : survives 14 ⟨40063,[40063,19939,9949],1,20⟩ = false := by decide +kernel

private theorem node333 : survives 14 ⟨31249,[31249,19939,9949,313],7,26⟩ = false := by decide +kernel

private theorem node334 : survives 14 ⟨49999,[49999,19939,9949,313],4,25⟩ = false := by decide +kernel

private theorem node335 : survives 14 ⟨199999,[199999,19939,9949,313],2,25⟩ = false := by decide +kernel

private theorem node336 : survives 14 ⟨79999,[79999,19939,9949,313],1,24⟩ = false := by decide +kernel

private theorem node337 : survives 15 ⟨19939,[19939,9949,313],8,20⟩ = false := by
  have row : children ⟨19939,[19939,9949,313],8,20⟩ = [⟨39877,[39877,9949,313],7,20⟩,⟨40063,[40063,19939,9949],1,20⟩,⟨31249,[31249,19939,9949,313],7,26⟩,⟨49999,[49999,19939,9949,313],4,25⟩,⟨199999,[199999,19939,9949,313],2,25⟩,⟨79999,[79999,19939,9949,313],1,24⟩] := by decide +kernel
  have terminal : decide ((⟨19939,[19939,9949,313],8,20⟩ : State).num = (⟨19939,[19939,9949,313],8,20⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node331,node332,node333,node334,node335,node336,Bool.false_or]

private theorem node338 : survives 15 ⟨15649,[15649,9949,997],9,21⟩ = false := by decide +kernel

private theorem node339 : survives 15 ⟨40063,[40063,9949,997],3,19⟩ = false := by decide +kernel

private theorem node340 : survives 15 ⟨31249,[31249,9949,997,313],9,25⟩ = false := by decide +kernel

private theorem node341 : survives 15 ⟨49999,[49999,9949,997,313],6,24⟩ = false := by decide +kernel

private theorem node342 : survives 15 ⟨79999,[79999,9949,997,313],3,23⟩ = false := by decide +kernel

private theorem node343 : survives 15 ⟨12799,[12799,9949,997,313],1,21⟩ = false := by decide +kernel

private theorem node344 : survives 16 ⟨9949,[9949,997,313],10,19⟩ = false := by
  have row : children ⟨9949,[9949,997,313],10,19⟩ = [⟨19897,[19897,997,313],9,19⟩,⟨19939,[19939,9949,313],8,20⟩,⟨15649,[15649,9949,997],9,21⟩,⟨40063,[40063,9949,997],3,19⟩,⟨31249,[31249,9949,997,313],9,25⟩,⟨49999,[49999,9949,997,313],6,24⟩,⟨79999,[79999,9949,997,313],3,23⟩,⟨12799,[12799,9949,997,313],1,21⟩] := by decide +kernel
  have terminal : decide ((⟨9949,[9949,997,313],10,19⟩ : State).num = (⟨9949,[9949,997,313],10,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node314,node337,node338,node339,node340,node341,node342,node343,Bool.false_or]

private theorem node345 : survives 16 ⟨39799,[39799,997,313],8,19⟩ = false := by decide +kernel

private theorem node346 : survives 15 ⟨19939,[19939,15919,313],5,19⟩ = false := by decide +kernel

private theorem node347 : survives 15 ⟨40063,[40063,15919,997],0,18⟩ = false := by decide +kernel

private theorem node348 : survives 15 ⟨31249,[31249,15919,997,313],6,24⟩ = false := by decide +kernel

private theorem node349 : survives 15 ⟨49999,[49999,15919,997,313],3,23⟩ = false := by decide +kernel

private theorem node350 : survives 16 ⟨15919,[15919,997,313],7,18⟩ = false := by
  have row : children ⟨15919,[15919,997,313],7,18⟩ = [⟨19939,[19939,15919,313],5,19⟩,⟨40063,[40063,15919,997],0,18⟩,⟨31249,[31249,15919,997,313],6,24⟩,⟨49999,[49999,15919,997,313],3,23⟩] := by decide +kernel
  have terminal : decide ((⟨15919,[15919,997,313],7,18⟩ : State).num = (⟨15919,[15919,997,313],7,18⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node346,node347,node348,node349,Bool.false_or]

private theorem node351 : survives 14 ⟨318349,[318349,31249,997,313],4,25⟩ = false := by decide +kernel

private theorem node352 : survives 14 ⟨509359,[509359,31249,997,313],1,24⟩ = false := by decide +kernel

private theorem node353 : survives 14 ⟨1246249,[1246249,31249,6367,313],4,27⟩ = false := by decide +kernel

private theorem node354 : survives 14 ⟨391249,[391249,31249,6367,997],4,27⟩ = false := by decide +kernel

private theorem node355 : survives 14 ⟨1564999,[1564999,31249,6367,997],2,27⟩ = false := by decide +kernel

private theorem node356 : survives 14 ⟨1249999,[1249999,31249,6367,997,313],1,30⟩ = false := by decide +kernel

private theorem node357 : survives 15 ⟨31249,[31249,6367,997,313],5,23⟩ = false := by
  have row : children ⟨31249,[31249,6367,997,313],5,23⟩ = [⟨318349,[318349,31249,997,313],4,25⟩,⟨509359,[509359,31249,997,313],1,24⟩,⟨1246249,[1246249,31249,6367,313],4,27⟩,⟨391249,[391249,31249,6367,997],4,27⟩,⟨1564999,[1564999,31249,6367,997],2,27⟩,⟨1249999,[1249999,31249,6367,997,313],1,30⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,6367,997,313],5,23⟩ : State).num = (⟨31249,[31249,6367,997,313],5,23⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node351,node352,node353,node354,node355,node356,Bool.false_or]

private theorem node358 : survives 15 ⟨49999,[49999,6367,997,313],2,22⟩ = false := by decide +kernel

private theorem node359 : survives 16 ⟨6367,[6367,997,313],6,17⟩ = false := by
  have row : children ⟨6367,[6367,997,313],6,17⟩ = [⟨31249,[31249,6367,997,313],5,23⟩,⟨49999,[49999,6367,997,313],2,22⟩] := by decide +kernel
  have terminal : decide ((⟨6367,[6367,997,313],6,17⟩ : State).num = (⟨6367,[6367,997,313],6,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node357,node358,Bool.false_or]

private theorem node360 : survives 16 ⟨25471,[25471,997,313],4,17⟩ = false := by decide +kernel

private theorem node361 : survives 16 ⟨31249,[31249,997,313,199],10,23⟩ = false := by decide +kernel

private theorem node362 : survives 16 ⟨49999,[49999,997,313,199],7,22⟩ = false := by decide +kernel

private theorem node363 : survives 16 ⟨12799,[12799,997,313,199],2,19⟩ = false := by decide +kernel

private theorem node364 : survives 16 ⟨51199,[51199,997,313,199],0,19⟩ = false := by decide +kernel

private theorem node365 : survives 17 ⟨997,[997,313,199],11,17⟩ = false := by
  have row : children ⟨997,[997,313,199],11,17⟩ = [⟨19939,[19939,313,199],9,18⟩,⟨15649,[15649,997,199],10,19⟩,⟨40063,[40063,997,199],4,17⟩,⟨9949,[9949,997,313],10,19⟩,⟨39799,[39799,997,313],8,19⟩,⟨15919,[15919,997,313],7,18⟩,⟨6367,[6367,997,313],6,17⟩,⟨25471,[25471,997,313],4,17⟩,⟨31249,[31249,997,313,199],10,23⟩,⟨49999,[49999,997,313,199],7,22⟩,⟨12799,[12799,997,313,199],2,19⟩,⟨51199,[51199,997,313,199],0,19⟩] := by decide +kernel
  have terminal : decide ((⟨997,[997,313,199],11,17⟩ : State).num = (⟨997,[997,313,199],11,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node264,node296,node297,node344,node345,node350,node359,node360,node361,node362,node363,node364,Bool.false_or]

private theorem node366 : survives 17 ⟨2503,[2503,499,199],9,17⟩ = false := by decide +kernel

private theorem node367 : survives 17 ⟨9949,[9949,499,313],11,19⟩ = false := by decide +kernel

private theorem node368 : survives 17 ⟨6367,[6367,499,313],7,17⟩ = false := by decide +kernel

private theorem node369 : survives 16 ⟨24979,[24979,499,313,199],9,22⟩ = false := by decide +kernel

private theorem node370 : survives 16 ⟨15649,[15649,1249,499,199],10,23⟩ = false := by decide +kernel

private theorem node371 : survives 15 ⟨19897,[19897,1249,499,313],9,23⟩ = false := by decide +kernel

private theorem node372 : survives 15 ⟨24979,[24979,9949,499,313],8,24⟩ = false := by decide +kernel

private theorem node373 : survives 15 ⟨15649,[15649,9949,1249,499],9,25⟩ = false := by decide +kernel

private theorem node374 : survives 15 ⟨31249,[31249,9949,1249,499,313],9,29⟩ = false := by decide +kernel

private theorem node375 : survives 15 ⟨12799,[12799,9949,1249,499,313],1,25⟩ = false := by decide +kernel

private theorem node376 : survives 16 ⟨9949,[9949,1249,499,313],10,23⟩ = false := by
  have row : children ⟨9949,[9949,1249,499,313],10,23⟩ = [⟨19897,[19897,1249,499,313],9,23⟩,⟨24979,[24979,9949,499,313],8,24⟩,⟨15649,[15649,9949,1249,499],9,25⟩,⟨31249,[31249,9949,1249,499,313],9,29⟩,⟨12799,[12799,9949,1249,499,313],1,25⟩] := by decide +kernel
  have terminal : decide ((⟨9949,[9949,1249,499,313],10,23⟩ : State).num = (⟨9949,[9949,1249,499,313],10,23⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node371,node372,node373,node374,node375,Bool.false_or]

private theorem node377 : survives 16 ⟨15919,[15919,1249,499,313],7,22⟩ = false := by decide +kernel

private theorem node378 : survives 16 ⟨6367,[6367,1249,499,313],6,21⟩ = false := by decide +kernel

private theorem node379 : survives 16 ⟨25471,[25471,1249,499,313],4,21⟩ = false := by decide +kernel

private theorem node380 : survives 15 ⟨24979,[24979,4999,499,313,199],6,26⟩ = false := by decide +kernel

private theorem node381 : survives 14 ⟨24979,[24979,15649,4999,499,199],5,28⟩ = false := by decide +kernel

private theorem node382 : survives 14 ⟨39799,[39799,15649,4999,1249,499],4,29⟩ = false := by decide +kernel

private theorem node383 : survives 14 ⟨15919,[15919,15649,4999,1249,499],3,28⟩ = false := by decide +kernel

private theorem node384 : survives 14 ⟨25471,[25471,15649,4999,1249,499],0,27⟩ = false := by decide +kernel

private theorem node385 : survives 14 ⟨31249,[31249,15649,4999,1249,499,199],6,33⟩ = false := by decide +kernel

private theorem node386 : survives 14 ⟨49999,[49999,15649,4999,1249,499,199],3,32⟩ = false := by decide +kernel

private theorem node387 : survives 15 ⟨15649,[15649,4999,1249,499,199],7,27⟩ = false := by
  have row : children ⟨15649,[15649,4999,1249,499,199],7,27⟩ = [⟨24979,[24979,15649,4999,499,199],5,28⟩,⟨39799,[39799,15649,4999,1249,499],4,29⟩,⟨15919,[15919,15649,4999,1249,499],3,28⟩,⟨25471,[25471,15649,4999,1249,499],0,27⟩,⟨31249,[31249,15649,4999,1249,499,199],6,33⟩,⟨49999,[49999,15649,4999,1249,499,199],3,32⟩] := by decide +kernel
  have terminal : decide ((⟨15649,[15649,4999,1249,499,199],7,27⟩ : State).num = (⟨15649,[15649,4999,1249,499,199],7,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node381,node382,node383,node384,node385,node386,Bool.false_or]

private theorem node388 : survives 15 ⟨40063,[40063,4999,1249,499,199],1,25⟩ = false := by decide +kernel

private theorem node389 : survives 13 ⟨62449,[62449,19897,4999,499,313],5,29⟩ = false := by decide +kernel

private theorem node390 : survives 13 ⟨24979,[24979,19897,4999,499,313],4,28⟩ = false := by decide +kernel

private theorem node391 : survives 13 ⟨99919,[99919,19897,4999,499,313],2,28⟩ = false := by decide +kernel

private theorem node392 : survives 13 ⟨31249,[31249,19897,4999,1249,499,313],5,33⟩ = false := by decide +kernel

private theorem node393 : survives 13 ⟨49999,[49999,19897,4999,1249,499,313],2,32⟩ = false := by decide +kernel

private theorem node394 : survives 14 ⟨19897,[19897,4999,1249,499,313],6,27⟩ = false := by
  have row : children ⟨19897,[19897,4999,1249,499,313],6,27⟩ = [⟨62449,[62449,19897,4999,499,313],5,29⟩,⟨24979,[24979,19897,4999,499,313],4,28⟩,⟨99919,[99919,19897,4999,499,313],2,28⟩,⟨31249,[31249,19897,4999,1249,499,313],5,33⟩,⟨49999,[49999,19897,4999,1249,499,313],2,32⟩] := by decide +kernel
  have terminal : decide ((⟨19897,[19897,4999,1249,499,313],6,27⟩ : State).num = (⟨19897,[19897,4999,1249,499,313],6,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node389,node390,node391,node392,node393,Bool.false_or]

private theorem node395 : survives 14 ⟨62449,[62449,9949,4999,499,313],6,29⟩ = false := by decide +kernel

private theorem node396 : survives 13 ⟨49957,[49957,9949,4999,499,313],4,28⟩ = false := by decide +kernel

private theorem node397 : survives 12 ⟨62497,[62497,24979,9949,4999,499,313],3,34⟩ = false := by decide +kernel

private theorem node398 : survives 12 ⟨49957,[49957,31249,9949,4999,499,313],3,34⟩ = false := by decide +kernel

private theorem node399 : survives 12 ⟨199831,[199831,31249,9949,4999,499,313],1,34⟩ = false := by decide +kernel

private theorem node400 : survives 12 ⟨49999,[49999,31249,24979,9949,4999,499,313],0,39⟩ = false := by decide +kernel

private theorem node401 : survives 13 ⟨31249,[31249,24979,9949,4999,499,313],4,34⟩ = false := by
  have row : children ⟨31249,[31249,24979,9949,4999,499,313],4,34⟩ = [⟨62497,[62497,24979,9949,4999,499,313],3,34⟩,⟨49957,[49957,31249,9949,4999,499,313],3,34⟩,⟨199831,[199831,31249,9949,4999,499,313],1,34⟩,⟨49999,[49999,31249,24979,9949,4999,499,313],0,39⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,24979,9949,4999,499,313],4,34⟩ : State).num = (⟨31249,[31249,24979,9949,4999,499,313],4,34⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node397,node398,node399,node400,Bool.false_or]

private theorem node402 : survives 13 ⟨49999,[49999,24979,9949,4999,499,313],1,33⟩ = false := by decide +kernel

private theorem node403 : survives 14 ⟨24979,[24979,9949,4999,499,313],5,28⟩ = false := by
  have row : children ⟨24979,[24979,9949,4999,499,313],5,28⟩ = [⟨49957,[49957,9949,4999,499,313],4,28⟩,⟨31249,[31249,24979,9949,4999,499,313],4,34⟩,⟨49999,[49999,24979,9949,4999,499,313],1,33⟩] := by decide +kernel
  have terminal : decide ((⟨24979,[24979,9949,4999,499,313],5,28⟩ : State).num = (⟨24979,[24979,9949,4999,499,313],5,28⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node396,node401,node402,Bool.false_or]

private theorem node404 : survives 13 ⟨159967,[159967,15649,9949,1249,499],1,29⟩ = false := by decide +kernel

private theorem node405 : survives 13 ⟨62449,[62449,15649,9949,4999,499],5,31⟩ = false := by decide +kernel

private theorem node406 : survives 13 ⟨99919,[99919,15649,9949,4999,499],2,30⟩ = false := by decide +kernel

private theorem node407 : survives 13 ⟨49999,[49999,15649,9949,4999,1249,499],2,34⟩ = false := by decide +kernel

private theorem node408 : survives 13 ⟨199999,[199999,15649,9949,4999,1249,499],0,34⟩ = false := by decide +kernel

private theorem node409 : survives 14 ⟨15649,[15649,9949,4999,1249,499],6,29⟩ = false := by
  have row : children ⟨15649,[15649,9949,4999,1249,499],6,29⟩ = [⟨159967,[159967,15649,9949,1249,499],1,29⟩,⟨62449,[62449,15649,9949,4999,499],5,31⟩,⟨99919,[99919,15649,9949,4999,499],2,30⟩,⟨49999,[49999,15649,9949,4999,1249,499],2,34⟩,⟨199999,[199999,15649,9949,4999,1249,499],0,34⟩] := by decide +kernel
  have terminal : decide ((⟨15649,[15649,9949,4999,1249,499],6,29⟩ : State).num = (⟨15649,[15649,9949,4999,1249,499],6,29⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node404,node405,node406,node407,node408,Bool.false_or]

private theorem node410 : survives 14 ⟨40063,[40063,9949,4999,1249,499],0,27⟩ = false := by decide +kernel

private theorem node411 : survives 14 ⟨31249,[31249,9949,4999,1249,499,313],6,33⟩ = false := by decide +kernel

private theorem node412 : survives 14 ⟨49999,[49999,9949,4999,1249,499,313],3,32⟩ = false := by decide +kernel

private theorem node413 : survives 14 ⟨79999,[79999,9949,4999,1249,499,313],0,31⟩ = false := by decide +kernel

private theorem node414 : survives 15 ⟨9949,[9949,4999,1249,499,313],7,27⟩ = false := by
  have row : children ⟨9949,[9949,4999,1249,499,313],7,27⟩ = [⟨19897,[19897,4999,1249,499,313],6,27⟩,⟨62449,[62449,9949,4999,499,313],6,29⟩,⟨24979,[24979,9949,4999,499,313],5,28⟩,⟨15649,[15649,9949,4999,1249,499],6,29⟩,⟨40063,[40063,9949,4999,1249,499],0,27⟩,⟨31249,[31249,9949,4999,1249,499,313],6,33⟩,⟨49999,[49999,9949,4999,1249,499,313],3,32⟩,⟨79999,[79999,9949,4999,1249,499,313],0,31⟩] := by decide +kernel
  have terminal : decide ((⟨9949,[9949,4999,1249,499,313],7,27⟩ : State).num = (⟨9949,[9949,4999,1249,499,313],7,27⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node394,node395,node403,node409,node410,node411,node412,node413,Bool.false_or]

private theorem node415 : survives 15 ⟨39799,[39799,4999,1249,499,313],5,27⟩ = false := by decide +kernel

private theorem node416 : survives 15 ⟨15919,[15919,4999,1249,499,313],4,26⟩ = false := by decide +kernel

private theorem node417 : survives 15 ⟨6367,[6367,4999,1249,499,313],3,25⟩ = false := by decide +kernel

private theorem node418 : survives 15 ⟨25471,[25471,4999,1249,499,313],1,25⟩ = false := by decide +kernel

private theorem node419 : survives 15 ⟨31249,[31249,4999,1249,499,313,199],7,31⟩ = false := by decide +kernel

private theorem node420 : survives 16 ⟨4999,[4999,1249,499,313,199],8,25⟩ = false := by
  have row : children ⟨4999,[4999,1249,499,313,199],8,25⟩ = [⟨24979,[24979,4999,499,313,199],6,26⟩,⟨15649,[15649,4999,1249,499,199],7,27⟩,⟨40063,[40063,4999,1249,499,199],1,25⟩,⟨9949,[9949,4999,1249,499,313],7,27⟩,⟨39799,[39799,4999,1249,499,313],5,27⟩,⟨15919,[15919,4999,1249,499,313],4,26⟩,⟨6367,[6367,4999,1249,499,313],3,25⟩,⟨25471,[25471,4999,1249,499,313],1,25⟩,⟨31249,[31249,4999,1249,499,313,199],7,31⟩] := by decide +kernel
  have terminal : decide ((⟨4999,[4999,1249,499,313,199],8,25⟩ : State).num = (⟨4999,[4999,1249,499,313,199],8,25⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node380,node387,node388,node414,node415,node416,node417,node418,node419,Bool.false_or]

private theorem node421 : survives 16 ⟨12799,[12799,1249,499,313,199],2,23⟩ = false := by decide +kernel

private theorem node422 : survives 16 ⟨5119,[5119,1249,499,313,199],1,22⟩ = false := by decide +kernel

private theorem node423 : survives 17 ⟨1249,[1249,499,313,199],11,21⟩ = false := by
  have row : children ⟨1249,[1249,499,313,199],11,21⟩ = [⟨24979,[24979,499,313,199],9,22⟩,⟨15649,[15649,1249,499,199],10,23⟩,⟨9949,[9949,1249,499,313],10,23⟩,⟨15919,[15919,1249,499,313],7,22⟩,⟨6367,[6367,1249,499,313],6,21⟩,⟨25471,[25471,1249,499,313],4,21⟩,⟨4999,[4999,1249,499,313,199],8,25⟩,⟨12799,[12799,1249,499,313,199],2,23⟩,⟨5119,[5119,1249,499,313,199],1,22⟩] := by decide +kernel
  have terminal : decide ((⟨1249,[1249,499,313,199],11,21⟩ : State).num = (⟨1249,[1249,499,313,199],11,21⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node369,node370,node376,node377,node378,node379,node420,node421,node422,Bool.false_or]

private theorem node424 : survives 17 ⟨4999,[4999,499,313,199],9,21⟩ = false := by decide +kernel

private theorem node425 : survives 16 ⟨2503,[2503,1999,499,199],5,20⟩ = false := by decide +kernel

private theorem node426 : survives 16 ⟨9949,[9949,1999,499,313],7,22⟩ = false := by decide +kernel

private theorem node427 : survives 16 ⟨6367,[6367,1999,499,313],3,20⟩ = false := by decide +kernel

private theorem node428 : survives 16 ⟨4999,[4999,1999,499,313,199],5,24⟩ = false := by decide +kernel

private theorem node429 : survives 17 ⟨1999,[1999,499,313,199],8,20⟩ = false := by
  have row : children ⟨1999,[1999,499,313,199],8,20⟩ = [⟨2503,[2503,1999,499,199],5,20⟩,⟨9949,[9949,1999,499,313],7,22⟩,⟨6367,[6367,1999,499,313],3,20⟩,⟨4999,[4999,1999,499,313,199],5,24⟩] := by decide +kernel
  have terminal : decide ((⟨1999,[1999,499,313,199],8,20⟩ : State).num = (⟨1999,[1999,499,313,199],8,20⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node425,node426,node427,node428,Bool.false_or]

private theorem node430 : survives 17 ⟨1279,[1279,499,313,199],4,18⟩ = false := by decide +kernel

private theorem node431 : survives 17 ⟨5119,[5119,499,313,199],2,18⟩ = false := by decide +kernel

private theorem node432 : survives 18 ⟨499,[499,313,199],12,17⟩ = false := by
  have row : children ⟨499,[499,313,199],12,17⟩ = [⟨997,[997,313,199],11,17⟩,⟨2503,[2503,499,199],9,17⟩,⟨9949,[9949,499,313],11,19⟩,⟨6367,[6367,499,313],7,17⟩,⟨1249,[1249,499,313,199],11,21⟩,⟨4999,[4999,499,313,199],9,21⟩,⟨1999,[1999,499,313,199],8,20⟩,⟨1279,[1279,499,313,199],4,18⟩,⟨5119,[5119,499,313,199],2,18⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,313,199],12,17⟩ : State).num = (⟨499,[499,313,199],12,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node365,node366,node367,node368,node423,node424,node429,node430,node431,Bool.false_or]

private theorem node433 : survives 18 ⟨1999,[1999,313,199],10,17⟩ = false := by decide +kernel

private theorem node434 : survives 18 ⟨1279,[1279,313,199],6,15⟩ = false := by decide +kernel

private theorem node435 : survives 19 ⟨313,[313,199],14,14⟩ = false := by
  have row : children ⟨313,[313,199],14,14⟩ = [⟨2503,[2503,199],11,14⟩,⟨397,[397,313],13,14⟩,⟨1249,[1249,313,199],13,18⟩,⟨499,[499,313,199],12,17⟩,⟨1999,[1999,313,199],10,17⟩,⟨1279,[1279,313,199],6,15⟩] := by decide +kernel
  have terminal : decide ((⟨313,[313,199],14,14⟩ : State).num = (⟨313,[313,199],14,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node203,node250,node251,node432,node433,node434,Bool.false_or]

private theorem node436 : survives 19 ⟨1249,[1249,199,157],14,18⟩ = false := by decide +kernel

private theorem node437 : survives 18 ⟨997,[997,199,157],12,17⟩ = false := by decide +kernel

private theorem node438 : survives 18 ⟨1249,[1249,499,199,157],12,21⟩ = false := by decide +kernel

private theorem node439 : survives 18 ⟨1999,[1999,499,199,157],9,20⟩ = false := by decide +kernel

private theorem node440 : survives 18 ⟨1279,[1279,499,199,157],5,18⟩ = false := by decide +kernel

private theorem node441 : survives 19 ⟨499,[499,199,157],13,17⟩ = false := by
  have row : children ⟨499,[499,199,157],13,17⟩ = [⟨997,[997,199,157],12,17⟩,⟨1249,[1249,499,199,157],12,21⟩,⟨1999,[1999,499,199,157],9,20⟩,⟨1279,[1279,499,199,157],5,18⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,199,157],13,17⟩ : State).num = (⟨499,[499,199,157],13,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node437,node438,node439,node440,Bool.false_or]

private theorem node442 : survives 19 ⟨1999,[1999,199,157],11,17⟩ = false := by decide +kernel

private theorem node443 : survives 19 ⟨1279,[1279,199,157],7,15⟩ = false := by decide +kernel

private theorem node444 : survives 20 ⟨199,[199,157],15,14⟩ = false := by
  have row : children ⟨199,[199,157],15,14⟩ = [⟨397,[397,157],14,14⟩,⟨313,[313,199],14,14⟩,⟨1249,[1249,199,157],14,18⟩,⟨499,[499,199,157],13,17⟩,⟨1999,[1999,199,157],11,17⟩,⟨1279,[1279,199,157],7,15⟩] := by decide +kernel
  have terminal : decide ((⟨199,[199,157],15,14⟩ : State).num = (⟨199,[199,157],15,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node202,node435,node436,node441,node442,node443,Bool.false_or]

private theorem node445 : survives 20 ⟨1279,[1279,157],10,13⟩ = false := by decide +kernel

private theorem node446 : survives 21 ⟨157,[157],18,12⟩ = false := by
  have row : children ⟨157,[157],18,12⟩ = [⟨313,[313],17,12⟩,⟨1249,[1249,157],17,16⟩,⟨499,[499,157],16,15⟩,⟨199,[199,157],15,14⟩,⟨1279,[1279,157],10,13⟩] := by decide +kernel
  have terminal : decide ((⟨157,[157],18,12⟩ : State).num = (⟨157,[157],18,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node16,node17,node18,node444,node445,Bool.false_or]

private theorem node447 : survives 21 ⟨631,[631],16,12⟩ = false := by decide +kernel

private theorem node448 : survives 21 ⟨499,[499,79],17,15⟩ = false := by decide +kernel

private theorem node449 : survives 19 ⟨631,[631,397],12,14⟩ = false := by decide +kernel

private theorem node450 : survives 19 ⟨1249,[1249,397,79],14,18⟩ = false := by decide +kernel

private theorem node451 : survives 18 ⟨997,[997,397,79],12,17⟩ = false := by decide +kernel

private theorem node452 : survives 18 ⟨1579,[1579,499,397],11,18⟩ = false := by decide +kernel

private theorem node453 : survives 18 ⟨631,[631,499,397],10,17⟩ = false := by decide +kernel

private theorem node454 : survives 18 ⟨1249,[1249,499,397,79],12,21⟩ = false := by decide +kernel

private theorem node455 : survives 18 ⟨1279,[1279,499,397,79],5,18⟩ = false := by decide +kernel

private theorem node456 : survives 19 ⟨499,[499,397,79],13,17⟩ = false := by
  have row : children ⟨499,[499,397,79],13,17⟩ = [⟨997,[997,397,79],12,17⟩,⟨1579,[1579,499,397],11,18⟩,⟨631,[631,499,397],10,17⟩,⟨1249,[1249,499,397,79],12,21⟩,⟨1279,[1279,499,397,79],5,18⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,397,79],13,17⟩ : State).num = (⟨499,[499,397,79],13,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node451,node452,node453,node454,node455,Bool.false_or]

private theorem node457 : survives 19 ⟨1279,[1279,397,79],7,15⟩ = false := by decide +kernel

private theorem node458 : survives 20 ⟨397,[397,79],15,14⟩ = false := by
  have row : children ⟨397,[397,79],15,14⟩ = [⟨631,[631,397],12,14⟩,⟨1249,[1249,397,79],14,18⟩,⟨499,[499,397,79],13,17⟩,⟨1279,[1279,397,79],7,15⟩] := by decide +kernel
  have terminal : decide ((⟨397,[397,79],15,14⟩ : State).num = (⟨397,[397,79],15,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node449,node450,node456,node457,Bool.false_or]

private theorem node459 : survives 20 ⟨631,[631,199],13,14⟩ = false := by decide +kernel

private theorem node460 : survives 20 ⟨1249,[1249,199,79],15,18⟩ = false := by decide +kernel

private theorem node461 : survives 19 ⟨997,[997,199,79],13,17⟩ = false := by decide +kernel

private theorem node462 : survives 19 ⟨631,[631,499,199],11,17⟩ = false := by decide +kernel

private theorem node463 : survives 19 ⟨1249,[1249,499,199,79],13,21⟩ = false := by decide +kernel

private theorem node464 : survives 19 ⟨1279,[1279,499,199,79],6,18⟩ = false := by decide +kernel

private theorem node465 : survives 20 ⟨499,[499,199,79],14,17⟩ = false := by
  have row : children ⟨499,[499,199,79],14,17⟩ = [⟨997,[997,199,79],13,17⟩,⟨631,[631,499,199],11,17⟩,⟨1249,[1249,499,199,79],13,21⟩,⟨1279,[1279,499,199,79],6,18⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,199,79],14,17⟩ : State).num = (⟨499,[499,199,79],14,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node461,node462,node463,node464,Bool.false_or]

private theorem node466 : survives 20 ⟨1279,[1279,199,79],8,15⟩ = false := by decide +kernel

private theorem node467 : survives 21 ⟨199,[199,79],16,14⟩ = false := by
  have row : children ⟨199,[199,79],16,14⟩ = [⟨397,[397,79],15,14⟩,⟨631,[631,199],13,14⟩,⟨1249,[1249,199,79],15,18⟩,⟨499,[499,199,79],14,17⟩,⟨1279,[1279,199,79],8,15⟩] := by decide +kernel
  have terminal : decide ((⟨199,[199,79],16,14⟩ : State).num = (⟨199,[199,79],16,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node458,node459,node460,node465,node466,Bool.false_or]

private theorem node468 : survives 18 ⟨15649,[15649,127],9,14⟩ = false := by decide +kernel

private theorem node469 : survives 18 ⟨10159,[10159,313],6,13⟩ = false := by decide +kernel

private theorem node470 : survives 17 ⟨15649,[15649,4999,127],6,18⟩ = false := by decide +kernel

private theorem node471 : survives 17 ⟨40063,[40063,4999,127],0,16⟩ = false := by decide +kernel

private theorem node472 : survives 17 ⟨10159,[10159,4999,313],3,17⟩ = false := by decide +kernel

private theorem node473 : survives 17 ⟨40639,[40639,4999,313],1,17⟩ = false := by decide +kernel

private theorem node474 : survives 17 ⟨31249,[31249,4999,313,127],6,22⟩ = false := by decide +kernel

private theorem node475 : survives 18 ⟨4999,[4999,313,127],7,16⟩ = false := by
  have row : children ⟨4999,[4999,313,127],7,16⟩ = [⟨15649,[15649,4999,127],6,18⟩,⟨40063,[40063,4999,127],0,16⟩,⟨10159,[10159,4999,313],3,17⟩,⟨40639,[40639,4999,313],1,17⟩,⟨31249,[31249,4999,313,127],6,22⟩] := by decide +kernel
  have terminal : decide ((⟨4999,[4999,313,127],7,16⟩ : State).num = (⟨4999,[4999,313,127],7,16⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node470,node471,node472,node473,node474,Bool.false_or]

private theorem node476 : survives 18 ⟨12799,[12799,313,127],1,14⟩ = false := by decide +kernel

private theorem node477 : survives 18 ⟨5119,[5119,313,127],0,13⟩ = false := by decide +kernel

private theorem node478 : survives 19 ⟨313,[313,127],10,12⟩ = false := by
  have row : children ⟨313,[313,127],10,12⟩ = [⟨15649,[15649,127],9,14⟩,⟨10159,[10159,313],6,13⟩,⟨4999,[4999,313,127],7,16⟩,⟨12799,[12799,313,127],1,14⟩,⟨5119,[5119,313,127],0,13⟩] := by decide +kernel
  have terminal : decide ((⟨313,[313,127],10,12⟩ : State).num = (⟨313,[313,127],10,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node468,node469,node475,node476,node477,Bool.false_or]

private theorem node479 : survives 19 ⟨2539,[2539,157],9,13⟩ = false := by decide +kernel

private theorem node480 : survives 19 ⟨1249,[1249,157,127],10,16⟩ = false := by decide +kernel

private theorem node481 : survives 16 ⟨39877,[39877,1993],6,15⟩ = false := by decide +kernel

private theorem node482 : survives 16 ⟨158749,[158749,1993,157],6,19⟩ = false := by decide +kernel

private theorem node483 : survives 16 ⟨63499,[63499,1993,157],5,18⟩ = false := by decide +kernel

private theorem node484 : survives 16 ⟨101599,[101599,1993,157],2,17⟩ = false := by decide +kernel

private theorem node485 : survives 16 ⟨40639,[40639,1993,157],1,16⟩ = false := by decide +kernel

private theorem node486 : survives 14 ⟨1249939,[1249939,1993,157,127],3,22⟩ = false := by decide +kernel

private theorem node487 : survives 14 ⟨506221,[506221,62497,157],4,21⟩ = false := by decide +kernel

private theorem node488 : survives 14 ⟨2491249,[2491249,62497,157,127],4,25⟩ = false := by decide +kernel

private theorem node489 : survives 14 ⟨638047,[638047,62497,1993],0,21⟩ = false := by decide +kernel

private theorem node490 : survives 14 ⟨784999,[784999,62497,1993,127],2,25⟩ = false := by decide +kernel

private theorem node491 : survives 14 ⟨1587499,[1587499,62497,1993,157],3,26⟩ = false := by decide +kernel

private theorem node492 : survives 14 ⟨1249999,[1249999,62497,1993,157,127],1,28⟩ = false := by decide +kernel

private theorem node493 : survives 15 ⟨62497,[62497,1993,157,127],5,21⟩ = false := by
  have row : children ⟨62497,[62497,1993,157,127],5,21⟩ = [⟨1249939,[1249939,1993,157,127],3,22⟩,⟨506221,[506221,62497,157],4,21⟩,⟨2491249,[2491249,62497,157,127],4,25⟩,⟨638047,[638047,62497,1993],0,21⟩,⟨784999,[784999,62497,1993,127],2,25⟩,⟨1587499,[1587499,62497,1993,157],3,26⟩,⟨1249999,[1249999,62497,1993,157,127],1,28⟩] := by decide +kernel
  have terminal : decide ((⟨62497,[62497,1993,157,127],5,21⟩ : State).num = (⟨62497,[62497,1993,157,127],5,21⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node486,node487,node488,node489,node490,node491,node492,Bool.false_or]

private theorem node494 : survives 15 ⟨196249,[196249,31249,1993,127],5,25⟩ = false := by decide +kernel

private theorem node495 : survives 15 ⟨158749,[158749,31249,1993,157],5,25⟩ = false := by decide +kernel

private theorem node496 : survives 15 ⟨63499,[63499,31249,1993,157],4,24⟩ = false := by decide +kernel

private theorem node497 : survives 15 ⟨253999,[253999,31249,1993,157],2,24⟩ = false := by decide +kernel

private theorem node498 : survives 15 ⟨101599,[101599,31249,1993,157],1,23⟩ = false := by decide +kernel

private theorem node499 : survives 15 ⟨199999,[199999,31249,1993,157,127],0,26⟩ = false := by decide +kernel

private theorem node500 : survives 16 ⟨31249,[31249,1993,157,127],6,21⟩ = false := by
  have row : children ⟨31249,[31249,1993,157,127],6,21⟩ = [⟨62497,[62497,1993,157,127],5,21⟩,⟨196249,[196249,31249,1993,127],5,25⟩,⟨158749,[158749,31249,1993,157],5,25⟩,⟨63499,[63499,31249,1993,157],4,24⟩,⟨253999,[253999,31249,1993,157],2,24⟩,⟨101599,[101599,31249,1993,157],1,23⟩,⟨199999,[199999,31249,1993,157,127],0,26⟩] := by decide +kernel
  have terminal : decide ((⟨31249,[31249,1993,157,127],6,21⟩ : State).num = (⟨31249,[31249,1993,157,127],6,21⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node493,node494,node495,node496,node497,node498,node499,Bool.false_or]

private theorem node501 : survives 16 ⟨49999,[49999,1993,157,127],3,20⟩ = false := by decide +kernel

private theorem node502 : survives 16 ⟨79999,[79999,1993,157,127],0,19⟩ = false := by decide +kernel

private theorem node503 : survives 17 ⟨1993,[1993,157,127],7,15⟩ = false := by
  have row : children ⟨1993,[1993,157,127],7,15⟩ = [⟨39877,[39877,1993],6,15⟩,⟨158749,[158749,1993,157],6,19⟩,⟨63499,[63499,1993,157],5,18⟩,⟨101599,[101599,1993,157],2,17⟩,⟨40639,[40639,1993,157],1,16⟩,⟨31249,[31249,1993,157,127],6,21⟩,⟨49999,[49999,1993,157,127],3,20⟩,⟨79999,[79999,1993,157,127],0,19⟩] := by decide +kernel
  have terminal : decide ((⟨1993,[1993,157,127],7,15⟩ : State).num = (⟨1993,[1993,157,127],7,15⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node481,node482,node483,node484,node485,node500,node501,node502,Bool.false_or]

private theorem node504 : survives 17 ⟨5023,[5023,997,127],3,15⟩ = false := by decide +kernel

private theorem node505 : survives 17 ⟨2539,[2539,997,157],6,16⟩ = false := by decide +kernel

private theorem node506 : survives 17 ⟨10159,[10159,997,157],4,16⟩ = false := by decide +kernel

private theorem node507 : survives 17 ⟨4999,[4999,997,157,127],5,19⟩ = false := by decide +kernel

private theorem node508 : survives 16 ⟨39979,[39979,997,157,127],2,19⟩ = false := by decide +kernel

private theorem node509 : survives 16 ⟨19939,[19939,1999,157,127],2,19⟩ = false := by decide +kernel

private theorem node510 : survives 16 ⟨39877,[39877,1999,997],3,18⟩ = false := by decide +kernel

private theorem node511 : survives 16 ⟨63499,[63499,1999,997,157],2,21⟩ = false := by decide +kernel

private theorem node512 : survives 16 ⟨31249,[31249,1999,997,157,127],3,24⟩ = false := by decide +kernel

private theorem node513 : survives 16 ⟨49999,[49999,1999,997,157,127],0,23⟩ = false := by decide +kernel

private theorem node514 : survives 17 ⟨1999,[1999,997,157,127],4,18⟩ = false := by
  have row : children ⟨1999,[1999,997,157,127],4,18⟩ = [⟨39979,[39979,997,157,127],2,19⟩,⟨19939,[19939,1999,157,127],2,19⟩,⟨39877,[39877,1999,997],3,18⟩,⟨63499,[63499,1999,997,157],2,21⟩,⟨31249,[31249,1999,997,157,127],3,24⟩,⟨49999,[49999,1999,997,157,127],0,23⟩] := by decide +kernel
  have terminal : decide ((⟨1999,[1999,997,157,127],4,18⟩ : State).num = (⟨1999,[1999,997,157,127],4,18⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node508,node509,node510,node511,node512,node513,Bool.false_or]

private theorem node515 : survives 18 ⟨997,[997,157,127],8,15⟩ = false := by
  have row : children ⟨997,[997,157,127],8,15⟩ = [⟨1993,[1993,157,127],7,15⟩,⟨5023,[5023,997,127],3,15⟩,⟨2539,[2539,997,157],6,16⟩,⟨10159,[10159,997,157],4,16⟩,⟨4999,[4999,997,157,127],5,19⟩,⟨1999,[1999,997,157,127],4,18⟩] := by decide +kernel
  have terminal : decide ((⟨997,[997,157,127],8,15⟩ : State).num = (⟨997,[997,157,127],8,15⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node503,node504,node505,node506,node507,node514,Bool.false_or]

private theorem node516 : survives 18 ⟨5023,[5023,499,127],4,15⟩ = false := by decide +kernel

private theorem node517 : survives 18 ⟨2539,[2539,499,157],7,16⟩ = false := by decide +kernel

private theorem node518 : survives 17 ⟨5023,[5023,1249,499,127],3,19⟩ = false := by decide +kernel

private theorem node519 : survives 17 ⟨2539,[2539,1249,499,157],6,20⟩ = false := by decide +kernel

private theorem node520 : survives 17 ⟨10159,[10159,1249,499,157],4,20⟩ = false := by decide +kernel

private theorem node521 : survives 17 ⟨4999,[4999,1249,499,157,127],5,23⟩ = false := by decide +kernel

private theorem node522 : survives 17 ⟨1999,[1999,1249,499,157,127],4,22⟩ = false := by decide +kernel

private theorem node523 : survives 18 ⟨1249,[1249,499,157,127],8,19⟩ = false := by
  have row : children ⟨1249,[1249,499,157,127],8,19⟩ = [⟨5023,[5023,1249,499,127],3,19⟩,⟨2539,[2539,1249,499,157],6,20⟩,⟨10159,[10159,1249,499,157],4,20⟩,⟨4999,[4999,1249,499,157,127],5,23⟩,⟨1999,[1999,1249,499,157,127],4,22⟩] := by decide +kernel
  have terminal : decide ((⟨1249,[1249,499,157,127],8,19⟩ : State).num = (⟨1249,[1249,499,157,127],8,19⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node518,node519,node520,node521,node522,Bool.false_or]

private theorem node524 : survives 18 ⟨4999,[4999,499,157,127],6,19⟩ = false := by decide +kernel

private theorem node525 : survives 18 ⟨1999,[1999,499,157,127],5,18⟩ = false := by decide +kernel

private theorem node526 : survives 18 ⟨1279,[1279,499,157,127],1,16⟩ = false := by decide +kernel

private theorem node527 : survives 19 ⟨499,[499,157,127],9,15⟩ = false := by
  have row : children ⟨499,[499,157,127],9,15⟩ = [⟨997,[997,157,127],8,15⟩,⟨5023,[5023,499,127],4,15⟩,⟨2539,[2539,499,157],7,16⟩,⟨1249,[1249,499,157,127],8,19⟩,⟨4999,[4999,499,157,127],6,19⟩,⟨1999,[1999,499,157,127],5,18⟩,⟨1279,[1279,499,157,127],1,16⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,157,127],9,15⟩ : State).num = (⟨499,[499,157,127],9,15⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node515,node516,node517,node523,node524,node525,node526,Bool.false_or]

private theorem node528 : survives 19 ⟨1999,[1999,157,127],7,15⟩ = false := by decide +kernel

private theorem node529 : survives 19 ⟨1279,[1279,157,127],3,13⟩ = false := by decide +kernel

private theorem node530 : survives 20 ⟨157,[157,127],11,12⟩ = false := by
  have row : children ⟨157,[157,127],11,12⟩ = [⟨313,[313,127],10,12⟩,⟨2539,[2539,157],9,13⟩,⟨1249,[1249,157,127],10,16⟩,⟨499,[499,157,127],9,15⟩,⟨1999,[1999,157,127],7,15⟩,⟨1279,[1279,157,127],3,13⟩] := by decide +kernel
  have terminal : decide ((⟨157,[157,127],11,12⟩ : State).num = (⟨157,[157,127],11,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node478,node479,node480,node527,node528,node529,Bool.false_or]

private theorem node531 : survives 20 ⟨631,[631,127],9,12⟩ = false := by decide +kernel

private theorem node532 : survives 20 ⟨1249,[1249,127,79],11,16⟩ = false := by decide +kernel

private theorem node533 : survives 20 ⟨499,[499,127,79],10,15⟩ = false := by decide +kernel

private theorem node534 : survives 18 ⟨2539,[2539,397,79],6,15⟩ = false := by decide +kernel

private theorem node535 : survives 18 ⟨1579,[1579,397,127],6,15⟩ = false := by decide +kernel

private theorem node536 : survives 18 ⟨631,[631,397,127],5,14⟩ = false := by decide +kernel

private theorem node537 : survives 18 ⟨1249,[1249,397,127,79],7,18⟩ = false := by decide +kernel

private theorem node538 : survives 18 ⟨499,[499,397,127,79],6,17⟩ = false := by decide +kernel

private theorem node539 : survives 18 ⟨1999,[1999,397,127,79],4,17⟩ = false := by decide +kernel

private theorem node540 : survives 18 ⟨1279,[1279,397,127,79],0,15⟩ = false := by decide +kernel

private theorem node541 : survives 19 ⟨397,[397,127,79],8,14⟩ = false := by
  have row : children ⟨397,[397,127,79],8,14⟩ = [⟨2539,[2539,397,79],6,15⟩,⟨1579,[1579,397,127],6,15⟩,⟨631,[631,397,127],5,14⟩,⟨1249,[1249,397,127,79],7,18⟩,⟨499,[499,397,127,79],6,17⟩,⟨1999,[1999,397,127,79],4,17⟩,⟨1279,[1279,397,127,79],0,15⟩] := by decide +kernel
  have terminal : decide ((⟨397,[397,127,79],8,14⟩ : State).num = (⟨397,[397,127,79],8,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node534,node535,node536,node537,node538,node539,node540,Bool.false_or]

private theorem node542 : survives 19 ⟨1579,[1579,199,127],7,15⟩ = false := by decide +kernel

private theorem node543 : survives 19 ⟨631,[631,199,127],6,14⟩ = false := by decide +kernel

private theorem node544 : survives 19 ⟨1249,[1249,199,127,79],8,18⟩ = false := by decide +kernel

private theorem node545 : survives 17 ⟨1993,[1993,199,127,79],5,17⟩ = false := by decide +kernel

private theorem node546 : survives 17 ⟨2539,[2539,997,199,79],4,18⟩ = false := by decide +kernel

private theorem node547 : survives 17 ⟨1579,[1579,997,199,127],4,18⟩ = false := by decide +kernel

private theorem node548 : survives 16 ⟨1993,[1993,1249,199,127,79],4,21⟩ = false := by decide +kernel

private theorem node549 : survives 16 ⟨2539,[2539,1249,997,199,79],3,22⟩ = false := by decide +kernel

private theorem node550 : survives 16 ⟨1579,[1579,1249,997,199,127],3,22⟩ = false := by decide +kernel

private theorem node551 : survives 16 ⟨4999,[4999,1249,997,199,127,79],2,25⟩ = false := by decide +kernel

private theorem node552 : survives 16 ⟨1999,[1999,1249,997,199,127,79],1,24⟩ = false := by decide +kernel

private theorem node553 : survives 17 ⟨1249,[1249,997,199,127,79],5,21⟩ = false := by
  have row : children ⟨1249,[1249,997,199,127,79],5,21⟩ = [⟨1993,[1993,1249,199,127,79],4,21⟩,⟨2539,[2539,1249,997,199,79],3,22⟩,⟨1579,[1579,1249,997,199,127],3,22⟩,⟨4999,[4999,1249,997,199,127,79],2,25⟩,⟨1999,[1999,1249,997,199,127,79],1,24⟩] := by decide +kernel
  have terminal : decide ((⟨1249,[1249,997,199,127,79],5,21⟩ : State).num = (⟨1249,[1249,997,199,127,79],5,21⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node548,node549,node550,node551,node552,Bool.false_or]

private theorem node554 : survives 17 ⟨1999,[1999,997,199,127,79],2,20⟩ = false := by decide +kernel

private theorem node555 : survives 18 ⟨997,[997,199,127,79],6,17⟩ = false := by
  have row : children ⟨997,[997,199,127,79],6,17⟩ = [⟨1993,[1993,199,127,79],5,17⟩,⟨2539,[2539,997,199,79],4,18⟩,⟨1579,[1579,997,199,127],4,18⟩,⟨1249,[1249,997,199,127,79],5,21⟩,⟨1999,[1999,997,199,127,79],2,20⟩] := by decide +kernel
  have terminal : decide ((⟨997,[997,199,127,79],6,17⟩ : State).num = (⟨997,[997,199,127,79],6,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node545,node546,node547,node553,node554,Bool.false_or]

private theorem node556 : survives 18 ⟨2539,[2539,499,199,79],5,18⟩ = false := by decide +kernel

private theorem node557 : survives 18 ⟨1579,[1579,499,199,127],5,18⟩ = false := by decide +kernel

private theorem node558 : survives 18 ⟨631,[631,499,199,127],4,17⟩ = false := by decide +kernel

private theorem node559 : survives 18 ⟨1249,[1249,499,199,127,79],6,21⟩ = false := by decide +kernel

private theorem node560 : survives 18 ⟨1999,[1999,499,199,127,79],3,20⟩ = false := by decide +kernel

private theorem node561 : survives 19 ⟨499,[499,199,127,79],7,17⟩ = false := by
  have row : children ⟨499,[499,199,127,79],7,17⟩ = [⟨997,[997,199,127,79],6,17⟩,⟨2539,[2539,499,199,79],5,18⟩,⟨1579,[1579,499,199,127],5,18⟩,⟨631,[631,499,199,127],4,17⟩,⟨1249,[1249,499,199,127,79],6,21⟩,⟨1999,[1999,499,199,127,79],3,20⟩] := by decide +kernel
  have terminal : decide ((⟨499,[499,199,127,79],7,17⟩ : State).num = (⟨499,[499,199,127,79],7,17⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node555,node556,node557,node558,node559,node560,Bool.false_or]

private theorem node562 : survives 19 ⟨1999,[1999,199,127,79],5,17⟩ = false := by decide +kernel

private theorem node563 : survives 19 ⟨1279,[1279,199,127,79],1,15⟩ = false := by decide +kernel

private theorem node564 : survives 20 ⟨199,[199,127,79],9,14⟩ = false := by
  have row : children ⟨199,[199,127,79],9,14⟩ = [⟨397,[397,127,79],8,14⟩,⟨1579,[1579,199,127],7,15⟩,⟨631,[631,199,127],6,14⟩,⟨1249,[1249,199,127,79],8,18⟩,⟨499,[499,199,127,79],7,17⟩,⟨1999,[1999,199,127,79],5,17⟩,⟨1279,[1279,199,127,79],1,15⟩] := by decide +kernel
  have terminal : decide ((⟨199,[199,127,79],9,14⟩ : State).num = (⟨199,[199,127,79],9,14⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node541,node542,node543,node544,node561,node562,node563,Bool.false_or]

private theorem node565 : survives 20 ⟨1279,[1279,127,79],4,13⟩ = false := by decide +kernel

private theorem node566 : survives 21 ⟨127,[127,79],12,12⟩ = false := by
  have row : children ⟨127,[127,79],12,12⟩ = [⟨157,[157,127],11,12⟩,⟨631,[631,127],9,12⟩,⟨1249,[1249,127,79],11,16⟩,⟨499,[499,127,79],10,15⟩,⟨199,[199,127,79],9,14⟩,⟨1279,[1279,127,79],4,13⟩] := by decide +kernel
  have terminal : decide ((⟨127,[127,79],12,12⟩ : State).num = (⟨127,[127,79],12,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node530,node531,node532,node533,node564,node565,Bool.false_or]

private theorem node567 : survives 22 ⟨79,[79],19,12⟩ = false := by
  have row : children ⟨79,[79],19,12⟩ = [⟨157,[157],18,12⟩,⟨631,[631],16,12⟩,⟨499,[499,79],17,15⟩,⟨199,[199,79],16,14⟩,⟨127,[127,79],12,12⟩] := by decide +kernel
  have terminal : decide ((⟨79,[79],19,12⟩ : State).num = (⟨79,[79],19,12⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node446,node447,node448,node467,node566,Bool.false_or]

private theorem node568 : survives 22 ⟨127,[127],16,11⟩ = false := by decide +kernel

private theorem node569 : survives 23 ⟨3,[],23,11⟩ = false := by
  have row : children ⟨3,[],23,11⟩ = [⟨499,[499],21,14⟩,⟨199,[199],20,13⟩,⟨79,[79],19,12⟩,⟨127,[127],16,11⟩] := by decide +kernel
  have terminal : decide ((⟨3,[],23,11⟩ : State).num = (⟨3,[],23,11⟩ : State).den+1) = false := by decide +kernel
  rw [survives, row, terminal]
  simp only [List.any_cons,List.any_nil,node0,node1,node567,node568,Bool.false_or]

theorem checked : survives 23 ⟨3,[],23,11⟩ = false := node569

end ForestBudget.Fixed11

namespace ForestBudget

/-- The fixed seed receives three distinguished twos, followed by a budget w.
The binary seed receives the m fives missing from the fixed-seed descent. -/
def SeedModel (a e m w : ℕ) : Prop :=
  6∣1+5^e ∧ V (1+5^e) 2=w+3 ∧ e-V (1+5^e) 5=m ∧
  (∀p∈support a e, p%3≠2) ∧
  ∀r, V (1+2^a) r+V (1+5^e) r =
    (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈support a e then 1 else 0)

theorem seed_mem {a e m w : ℕ} (hm : 0 < m) (h : SeedModel a e m w) :
    e∈ends w ⟨3,[],w,m⟩ := by
  obtain ⟨v,xs,eq,f⟩ := fit_of_general_counts hm h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  rw [eq]
  exact exponent_mem f (length_budget f)

theorem finite_seed_exponents {m : ℕ} (hm : 0 < m) (w : ℕ) :
    {e : ℕ | ∃a, SeedModel a e m w}.Finite := by
  apply (ends w ⟨3,[],w,m⟩).toFinset.finite_toSet.subset
  rintro e ⟨a,h⟩
  exact List.mem_toFinset.mpr (seed_mem hm h)

theorem no_eleven {a e : ℕ} (h : SeedModel a e 11 23) : False := by
  obtain ⟨v,xs,_,f⟩ := fit_of_general_counts (by decide : 0<11) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have poss := survives_of_fits f (length_budget f)
  change survives 23 ⟨3,[],23,11⟩=true at poss
  rw [Fixed11.checked] at poss
  contradiction

/-- The lower bound eleven in the higher-budget case improves to thirteen. -/
theorem at_least_thirteen {a e b : ℕ} (h : 11≤b)
    (q : V (1+5^e) 2 = Nat.log 2 (5^b)+1)
    (mass : 4*5^b<3*2^(V (1+5^e) 2))
    (six : 6∣1+5^e) (budget : e-V (1+5^e) 5=b)
    (mods : ∀p∈support a e, p%3≠2)
    (counts : ∀r, V (1+2^a) r+V (1+5^e) r =
      (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈support a e then 1 else 0)) :
    13≤b := by
  by_contra! low
  interval_cases b
  · exact no_eleven ⟨six,q.trans (by decide),budget,mods,counts⟩
  · rw [q] at mass
    exact (by decide : ¬ 4*5^12<3*2^(Nat.log 2 (5^12)+1)) mass

end ForestBudget
