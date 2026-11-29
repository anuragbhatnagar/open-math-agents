import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer

/-!
# Prime multiplicities in the binary exponent of a unitary perfect number

Write a for the exponent of two and c for the product of the repeated odd prime powers.
If a is two modulo four, q is a prime at least five and q^(2l+1) divides a, then
2^l ≤ c. If c = z^e for a prime z, then q^(2e+3) cannot divide a.
The two final theorems are UnitaryMultiplicity.bound_by_core and UnitaryMultiplicity.prime_power_core.

Mersenne primes are forced by the abundance of a closed prime-successor forest.

The path and leaf tail estimates are due to Adam Carter (@adammcarter),
from the accepted reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.
-/

namespace UnitaryPerfectMersenneWindow
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- If every Mersenne leaf starts at or above N, the ordinary abundance is bounded by its tail. -/
theorem closed_tail {P : Finset ℕ} {N : ℕ} (hN : 4 ≤ N)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ P)
    (once : ∀ p ∈ P, ∀ r ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ r+1 → p = r)
    (leaves : ∀ p ∈ P, ∀ b : ℕ, p+1=2^b → N ≤ p) :
    ∏ p ∈ P, (1+1/(p:ℚ)) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
  have child {p : ℕ} (hp : p ∈ P) (ne : g p ≠ 1) : g p ∈ P ∧ 2*g p ≤ p+1 := by
    obtain ⟨c,c2,_⟩ := (hg p).2.2.1 ne
    exact ⟨closed p hp _ c c2 (hg p).1, two_mul_le c c2 (pr p hp).1 (pr p hp).2 (hg p).1⟩
  have ne1 {p : ℕ} (h : g p ∈ P) : g p ≠ 1 := (pr _ h).1.ne_one
  let Q := P.filter (fun p => g p ∉ P)
  have bound : ∏ p ∈ P, (1+1/(p:ℚ)) ≤ ∏ p ∈ Q, β p := by
    apply path_bound g β _ P rfl
    · exact fun p hp => (pr p hp).1.pos
    · intro p hp h; have := (child hp (ne1 h)).2; have := (pr p hp).1.two_le; omega
    · intro p hp r hr hin eq
      exact once p hp r hr _ hin (hg p).1 (eq ▸ (hg r).1)
    · exact fun p hp => one_add_le_B (pr p hp).1.two_le
    · intro p hp h
      exact B_step (pr _ h).1.two_le (child hp (ne1 h)).2
  have pow {p : ℕ} (hp : p ∈ Q) : ∃ b : ℕ, p+1=2^b := by
    obtain ⟨hp,out⟩ := Finset.mem_filter.mp hp
    have one : g p = 1 := by by_contra ne; exact out (child hp ne).1
    exact two_pow_of_no_odd_prime fun c hc c2 hcd => (Finset.notMem_empty c) ((hg p).2.1 one c hc c2 hcd)
  apply bound.trans
  apply tail_bound _ Q N rfl hN
  · intro p hp
    obtain ⟨b,e⟩ := pow hp
    exact leaves p (Finset.mem_filter.mp hp).1 b e
  · intro p hp r hr lt
    obtain ⟨b,e⟩ := pow hp
    obtain ⟨b',e'⟩ := pow hr
    have h : b<b' := by by_contra! rev; have := Nat.pow_le_pow_right (by decide : 0<2) rev; omega
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at h2
    omega

/-- The unique odd exponent in {k+1,k+2} must supply a Mersenne leaf in this mass interval. -/
theorem mersenne_window {P : Finset ℕ} {k : ℕ} (hk : 2 ≤ k)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ P)
    (once : ∀ p ∈ P, ∀ r ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ r+1 → p = r)
    (lo : (2*(2:ℚ)^k)/(2*2^k-1) < ∏ p ∈ P, (1+1/(p:ℚ)))
    (hi : (∏ p ∈ P, (1+1/(p:ℚ))) < (2:ℚ)^k/(2^k-1)) :
    ∃ b : ℕ, k < b ∧ b ≤ k+2 ∧ Odd b ∧ 2^b-1 ∈ P := by
  classical
  let x : ℕ := 2^k
  have hx : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hxq : (4:ℚ) ≤ x := by exact_mod_cast hx
  have castx : (x:ℚ) = 2^k := by dsimp [x]; norm_cast
  rw [←castx] at hi lo
  by_contra! no
  apply (not_lt_of_ge ?_) lo
  have w := closed_tail (P:=P) (N:=8*x-1) (by omega) pr closed once
  have tail := w (by
    intro p hp b eq
    have big : k < b := by
      by_contra! small
      have hle : p+1 ≤ x := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) small
      have hp0 := (pr p hp).1.pos
      have prod : 1+1/(p:ℚ) ≤ ∏ r ∈ P, (1+1/(r:ℚ)) := by
        have single : ({p} : Finset ℕ) ⊆ P := by simpa using hp
        have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun r : ℕ => 1+1/(r:ℚ)) single
          (fun r _ => by positivity) (fun r _ _ => le_add_of_nonneg_right (by positivity))
        simpa using h
      have lhs := prod.trans_lt hi
      have pq : (p:ℚ)+1 ≤ x := by exact_mod_cast hle
      have ppos : (0:ℚ) < p := by exact_mod_cast hp0
      rw [lt_div_iff₀ (by linarith : 0<(x:ℚ)-1)] at lhs
      field_simp at lhs
      nlinarith
    have ep : p = 2^b-1 := by omega
    have primeB := Nat.Prime.of_mersenne (p:=b) (show (mersenne b).Prime by simpa [mersenne,←ep] using (pr p hp).1)
    have odd := primeB.eq_two_or_odd.resolve_left (by omega)
    have large : k+3 ≤ b := by
      by_contra! ab
      exact (no b big (by omega) (Nat.odd_iff.mpr odd)) (ep ▸ hp)
    have e := Nat.pow_le_pow_right (by decide : 0<2) large
    rw [pow_add] at e
    change x*2^3 ≤ 2^b at e
    omega)
  have Nq : ((8*x-1:ℕ):ℚ) = 8*(x:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ 8*x)]; push_cast; ring
  rw [Nq] at tail
  have rat : (8*(x:ℚ)-1+1)/(8*x-1-3) = 2*x/(2*x-1) := by
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  rwa [rat] at tail


/-- The normalized ratio of a geometric block occupies this window for every power at least three. -/
theorem geometric_window {x : ℚ} (hx : 4 ≤ x) {d : ℕ} (hd : 3 ≤ d) :
    (2*x)/(2*x-1) < (1+1/x)/(1+1/x^d) ∧ (1+1/x)/(1+1/x^d) < x/(x-1) := by
  have xp : 0 < x := by linarith
  have xdp : 0 < x^d := pow_pos xp _
  have xlarge : x^3 ≤ x^d := pow_le_pow_right₀ (by linarith) hd
  have posd : 0 < 1 + 1/x^d := by positivity
  constructor
  · apply (div_lt_div_iff₀ (by linarith) posd).mpr
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (sub_nonneg.mpr xlarge),
      mul_nonneg (sq_nonneg x) (show 0 ≤ x-4 by linarith)]
  · apply (div_lt_div_iff₀ posd (by linarith)).mpr
    have h : 1 < 1 + 1/x^d := by linarith [one_div_pos.mpr xdp]
    have h' := mul_lt_mul_of_pos_left h xp
    calc
      (1+1/x)*(x-1) < x := by field_simp; linarith
      _ < x*(1+1/x^d) := by simpa using h'


/-- For even k, a closed geometric block forces 2^(k+1)-1 to be prime. -/
theorem geometric_mersenne {P : Finset ℕ} {k d : ℕ} (hk : 2 ≤ k) (even : Even k) (hd : 3 ≤ d)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ P)
    (once : ∀ p ∈ P, ∀ r ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ r+1 → p = r)
    (mass : (∏ p ∈ P, (1+1/(p:ℚ))) = (1+1/(2:ℚ)^k)/(1+1/((2:ℚ)^k)^d)) :
    2^(k+1)-1 ∈ P ∧ (2^(k+1)-1).Prime ∧ (k+1).Prime := by
  have hx : (4:ℚ) ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨lo,hi⟩ := geometric_window hx hd
  rw [←mass] at lo hi
  obtain ⟨b,hb,hB,⟨i,hi'⟩,mem⟩ := mersenne_window hk pr closed once lo hi
  obtain ⟨j,hj⟩ := even
  have eq : b = k+1 := by omega
  rw [eq] at mem
  exact ⟨mem, (pr _ mem).1, Nat.Prime.of_mersenne (by simpa [mersenne] using (pr _ mem).1)⟩

end UnitaryPerfectMersenneWindow

namespace GeometricCharge
open Finset UnitaryPerfectMersenneWindow
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem dyadic_rigidity {x y : ℚ} {s t : ℕ} (hx : 1 ≤ x) (hX : x < 2)
    (hy : 1 ≤ y) (hY : y < 2) (eqn : x*2^s=y*2^t) : x=y := by
  have direction (a b : ℚ) (u v : ℕ) (ha : a<2) (hb : 1≤b) (eqn : a*2^u=b*2^v) : v ≤ u := by
    by_contra! h
    have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at step
    have fw := mul_lt_mul_of_pos_right ha (show (0:ℚ)<2^u by positivity)
    have bw := mul_le_mul_of_nonneg_right hb (show (0:ℚ)≤2^v by positivity)
    linarith
  have e := Nat.le_antisymm (direction y x t s hY hx eqn.symm) (direction x y s t hX hy eqn)
  subst t
  exact mul_right_cancel₀ (by positivity) eqn

/-- An ordinary component allocated a geometric factor needs some odd output whenever
the next exponent is composite. This uses only the local component balance. -/
theorem requires_odd_output {k d C t : ℕ} {T : Finset ℕ} (hk : 2 ≤ k) (ev : Even k)
    (hd : 3 ≤ d) (bad : ¬(k+1).Prime)
    (block : 2^(k*d)+1 = (2^k+1)*C)
    (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (small : (∏ p ∈ T, (1+1/(p:ℚ))) < 2)
    (row : C * (∏ p ∈ T,(p+1)) = 2^t * ∏ p ∈ T,p) : False := by
  let A := ∏ p ∈ T, (1+1/(p:ℚ))
  let B := (2:ℚ)^k
  let W := (1+1/B)/(1+1/B^d)
  have A1 : 1 ≤ A := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have B4 : 4 ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have win := geometric_window B4 hd
  have W1 : 1 ≤ W := by
    apply le_of_lt (lt_trans ?_ win.1)
    rw [lt_div_iff₀ (by linarith : 0 < 2*B-1)]
    linarith
  have W2 : W < 2 := by
    apply lt_trans win.2
    rw [div_lt_iff₀ (by linarith : 0 < B-1)]
    linarith
  have Bpos : 0 < B := by linarith
  have pq : (0:ℚ)<∏ p ∈ T,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have mass : A*(C:ℚ) = 2^t := by
    have r : (C:ℚ) * (∏ p ∈ T,((p:ℚ)+1)) = 2^t * ∏ p ∈ T,(p:ℚ) := by
      have cast := congrArg (Nat.cast : ℕ → ℚ) row
      push_cast at cast
      exact cast
    have a : A = (∏ p ∈ T,((p:ℚ)+1))/(∏ p ∈ T,(p:ℚ)) := by
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have h : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
      field_simp
    rw [a]
    field_simp
    linarith
  have eq : B^d+1 = (B+1)*(C:ℚ) := by
    dsimp [B]
    rw [←pow_mul]
    exact_mod_cast block
  have pow_adjust : B*(2:ℚ)^(k*d-k) = B^d := by
    have u : k ≤ k*d := by nlinarith only [Nat.mul_le_mul_left k (show 1≤d by omega)]
    dsimp [B]
    rw [←pow_add,←pow_mul, Nat.add_sub_of_le u]
  have corr : W*(C:ℚ) = 2^(k*d-k) := by
    have posd : 0 < B^d := pow_pos Bpos _
    have form : W = (B+1)*B^d/(B*(B^d+1)) := by
      dsimp [W]
      field_simp
    rw [form,div_mul_eq_mul_div,div_eq_iff (by positivity)]
    calc _ = B^d*((B+1)*(C:ℚ)) := by ring
         _ = _ := by rw [←eq,←pow_adjust]; ring
  have rel : A*(2:ℚ)^(k*d-k) = W*(2:ℚ)^t := by rw [←corr,←mass]; ring
  have fixed := dyadic_rigidity A1 small W1 W2 rel
  have eq0 : (2^0+1)*C*(∏ p ∈ T,(p+1)) = 2^(0+1)*(2^t)*(∏ p ∈ T,p) := by
    simpa only [pow_zero,zero_add,pow_one,mul_assoc] using congrArg (fun z : ℕ => 2*z) row
  obtain ⟨ch,_,one,_⟩ := facts pr (prime_dvd_prime_pow (e:=t) Nat.prime_two) eq0
  exact bad (geometric_mersenne hk ev hd pr
    (fun p hp c hc h2 hdv => ch c hc h2 (by simpa using h2) p hp hdv)
    (fun p hp r hr c hcp h1 h2 => one c (pr c hcp).1 (pr c hcp).2
      (by simpa using (pr c hcp).2) p hp r hr h1 h2) fixed).2.2

end GeometricCharge


/- Assign the ordinary primes of a unitary-perfect balance to any prescribed factorization
of its sources. In decreasing prime order, each prime divides a current source factor. -/

namespace UnitaryFactorPartition
open Finset

theorem partition {I : Type*} [Fintype I] [DecidableEq I] (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (F : I → ℕ) {D : ℕ}
    (eqn : (∏ i, F i) * (∏ p ∈ P, (p+1)) = D * ∏ p ∈ P, p) :
    ∃ R : I → ℕ, ∃ T : I → Finset ℕ, (∏ i, R i) = D ∧
      (∀ i, T i ⊆ P) ∧
      ∀ i, F i * (∏ p ∈ T i,(p+1)) = R i * ∏ p ∈ T i,p := by
  classical
  induction P using Finset.induction_on_max generalizing F with
  | empty =>
    exact ⟨F,fun _ => ∅,by simpa using eqn,fun _ => Subset.rfl,fun _ => by simp⟩
  | insert p P smaller ih =>
    have pp := pr p (by simp)
    have hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => pr q (mem_insert_of_mem hq)
    have outside : p ∉ P := fun h => (lt_irrefl _) (smaller _ h)
    have free : ¬ p ∣ ∏ r ∈ insert p P, (r+1) := by
      intro h
      obtain ⟨r,hr,hd⟩ := (pp.1.prime.dvd_finsetProd_iff _).mp h
      have hle := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pp.1 pp.2 (pr r hr).1 (pr r hr).2 hd
      rcases mem_insert.mp hr with rfl | hr
      · have := pp.1.two_le; omega
      · have := smaller _ hr; have := pp.1.two_le; omega
    have all : p ∣ (∏ i, F i) * (∏ r ∈ insert p P,(r+1)) := by
      rw [eqn, prod_insert outside]
      exact (dvd_mul_right p _).mul_left D
    have src := (pp.1.dvd_mul.mp all).resolve_right free
    obtain ⟨i,_,hi⟩ := (pp.1.prime.dvd_finsetProd_iff _).mp src
    obtain ⟨u,hu⟩ := hi
    let G := Function.update F i (u*(p+1))
    have orig := Finset.mul_prod_erase (Finset.univ : Finset I) F (Finset.mem_univ i)
    have updated : (∏ j,G j) = (u*(p+1))*∏ j ∈ Finset.univ.erase i,F j :=
      by simpa only [G,Finset.sdiff_singleton_eq_erase] using
           Finset.prod_update_of_mem (Finset.mem_univ i) F (u*(p+1))
    have reduced : (∏ j,G j) * (∏ r ∈ P,(r+1)) = D * ∏ r ∈ P,r := by
      rw [prod_insert outside, prod_insert outside, ←orig, hu] at eqn
      rw [updated]
      apply Nat.eq_of_mul_eq_mul_left pp.1.pos
      calc _ = (p*u * (∏ j ∈ univ.erase i,F j)) * ((p+1)*(∏ r ∈ P,(r+1))) := by ring
           _ = _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using eqn
    obtain ⟨R,T,hR,hT,row⟩ := ih hP G reduced
    refine ⟨R,Function.update T i (insert p (T i)),hR,?_,?_⟩
    · intro j
      by_cases e : j=i
      · subst j; simpa using Finset.insert_subset_insert p (hT i)
      · simpa [Function.update_of_ne e] using (hT j).trans (subset_insert p P)
    · intro j
      by_cases e : j=i
      · subst j
        have ne : p ∉ T i := fun h => outside (hT i h)
        simp only [Function.update_self,prod_insert ne,hu]
        have h := row i
        simp only [G,Function.update_self] at h
        calc _ = p*(u*(p+1)*(∏ q ∈ T i,(q+1))) := by ring
             _ = _ := by rw [h]; ring
      · simpa only [G,Function.update_of_ne e] using row j

end UnitaryFactorPartition

/- Disjoint geometric factors at even powers of an odd prime in a binary exponent. -/

namespace UnitaryGeometricTower
open Finset

def exponent (q j : ℕ) := 2*q^j
def source (q j : ℕ) := 2^exponent q j+1
def block (q j : ℕ) := source q (j+1) / source q j

theorem next_exponent (q j : ℕ) : exponent q (j+1) = exponent q j * q := by
  simp only [exponent,pow_succ,mul_assoc]

theorem divides_next (q j : ℕ) (odd : Odd q) : source q j ∣ source q (j+1) := by
  simpa only [source,next_exponent,pow_mul,one_pow] using
    Odd.nat_add_dvd_pow_add_pow (2^exponent q j) 1 odd

theorem block_spec (q j : ℕ) (odd : Odd q) :
    2^(exponent q j*q)+1 = (2^exponent q j+1)*block q j := by
  change _ = source q j * (source q (j+1) / source q j)
  rw [Nat.mul_div_cancel' (divides_next q j odd)]
  rw [source,next_exponent]

theorem product_dvd (q l : ℕ) (odd : Odd q) :
    (∏ j ∈ range l, block q (2*j+2)) ∣ source q (2*l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ]
    have next : source q (2*l+1) ∣ source q (2*l+2) := divides_next q (2*l+1) odd
    have split := Nat.mul_div_cancel' (divides_next q (2*l+2) odd)
    rw [show 2*(l+1)+1 = (2*l+2)+1 by omega,←split]
    exact mul_dvd_mul (ih.trans next) dvd_rfl

theorem composite_exponent {q : ℕ} (pr : q.Prime) (big : 5 ≤ q) (j : ℕ) :
    ¬(exponent q (2*j+2)+1).Prime := by
  have h3 : ¬3∣q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h; omega : False)
  have q3 : q%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have r : q^2 % 3 = 1 := by
    rw [pow_two,Nat.mul_mod]
    have h : q%3=1 ∨ q%3=2 := by omega
    rcases h with h|h <;> simp [h]
  have p : q^(2*j+2) % 3 = 1 := by
    rw [show 2*j+2 = 2*(j+1) by omega,pow_mul,Nat.pow_mod,(show q^2%3=1 from r),one_pow]
    decide
  have divides : 3∣exponent q (2*j+2)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    unfold exponent
    rw [Nat.add_mod,Nat.mul_mod,p]
  intro h
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp divides
  have hle := Nat.pow_le_pow_right (show 0<q by omega) (show 1≤2*j+2 by omega)
  simp only [pow_one] at hle
  dsimp [exponent] at e
  omega

theorem power_source {q l a : ℕ} (mod4 : a%4=2) (oddq : Odd q) (dvd : q^(2*l+1) ∣ a) :
    source q (2*l+1) ∣ 2^a+1 := by
  obtain ⟨v,hv⟩ := dvd
  have oddfactor : Odd (q^(2*l+1)) := oddq.pow
  have vv : 2∣v := by
    have two : 2∣q^(2*l+1)*v := by rw [←hv]; omega
    exact (Nat.prime_two.dvd_mul.mp two).resolve_left (by obtain ⟨r,hr⟩ := oddfactor; omega)
  obtain ⟨u,hu⟩ := vv
  have au : a = exponent q (2*l+1)*u := by unfold exponent; rw [hv,hu]; ring
  have ou : Odd u := by
    rcases Nat.even_or_odd u with ev|od
    · obtain ⟨s,hs⟩ := ev
      have four : 4∣a := ⟨q^(2*l+1)*s,by rw [au,hs]; unfold exponent; ring⟩
      omega
    · exact od
  rw [au, pow_mul]
  simpa only [source,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^exponent q (2*l+1)) 1 ou

end UnitaryGeometricTower

/- A bound for arbitrary odd cores when the binary exponent is twice an odd number. -/

namespace UnitaryCoreBound
open Finset UnitaryGeometricTower

private theorem odd_part_prod {I : Type*} (T : Finset I) (f : I → ℕ) :
    ordCompl[2] (∏ i ∈ T,f i) = ∏ i ∈ T, ordCompl[2] (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [prod_insert hi,prod_insert hi,Nat.ordCompl_mul,ih]

/-- Every pair of additional levels in a prime-power tower costs an odd factor of the core. -/
theorem tower_bound {P : Finset ℕ} {S a h c q l z : ℕ} (hc : 0<c)
    (least : ∀ r, r ∣ c → 1 < r → z ≤ r)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2) (fits : 2^a+1 ∣ S)
    (balance : S*(∏ p ∈ P,(p+1))=(2^h*c)*(∏ p ∈ P,p))
    (small : (∏ p ∈ P,(1+1/(p:ℚ))) < 2)
    (mod4 : a%4=2) (prime : q.Prime) (big : 5≤q) (top : q^(2*l+1)∣a) : z^l ≤ c := by
  classical
  have odd : Odd q := Nat.odd_iff.mpr (prime.eq_two_or_odd.resolve_left (by omega))
  let blocks (i : Fin l) := block q (2*i.val+2)
  have bd : (∏ i,blocks i) ∣ S := by
    rw [show (∏ i,blocks i)=(∏ j ∈ range l,block q (2*j+2)) from Fin.prod_univ_eq_prod_range (fun j => block q (2*j+2)) l]
    exact ((product_dvd q l odd).trans (power_source mod4 odd top)).trans fits
  obtain ⟨v,hv⟩ := bd
  let F : Option (Fin l) → ℕ := fun i => i.elim v blocks
  have split : (∏ i,F i)=S := by rw [Fintype.prod_option]; simpa [F,mul_comm] using hv.symm
  obtain ⟨R,T,tot,sub,row⟩ := UnitaryFactorPartition.partition P pr F (D:=2^h*c)
    (by simpa only [split] using balance)
  have posR (i : Option (Fin l)) : R i ≠ 0 := by
    intro bad
    have z : (∏ j,R j)=0 := Finset.prod_eq_zero (mem_univ i) bad
    have pos : 0 < 2^h*c := by positivity
    omega
  have totalOdd := congrArg (fun n : ℕ => ordCompl[2] n) tot
  change ordCompl[2] (∏ i,R i) = ordCompl[2] (2^h*c) at totalOdd
  rw [odd_part_prod,Nat.ordCompl_self_pow_mul c h Nat.prime_two] at totalOdd
  have dvdCore (i : Option (Fin l)) : ordCompl[2] (R i) ∣ c := by
    apply Dvd.dvd.trans _ (Nat.div_dvd_of_dvd (Nat.ordProj_dvd c 2))
    rw [←totalOdd]
    exact Finset.dvd_prod_of_mem (fun j => ordCompl[2] (R j)) (mem_univ i)
  have pay (i : Fin l) : z ≤ ordCompl[2] (R (some i)) := by
    apply least _ (dvdCore _)
    have pos := Nat.ordCompl_pos 2 (posR (some i))
    by_contra! low
    have one : ordCompl[2] (R (some i))=1 := by omega
    have pure := Nat.ordProj_mul_ordCompl_eq_self (R (some i)) 2
    rw [one,mul_one] at pure
    have eqn := row (some i)
    rw [←pure] at eqn
    have submass := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) (sub (some i))
      (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
    apply GeometricCharge.requires_odd_output (k:=exponent q (2*i.val+2)) (d:=q) (C:=blocks i)
      (t:=(R (some i)).factorization 2) (T:=T (some i))
      (by unfold exponent; have := Nat.one_le_pow (2*i.val+2) q (by omega); omega)
      (even_two_mul _) (by omega) (composite_exponent prime big i.val)
      (block_spec q _ odd) (fun p hp => pr p (sub _ hp)) (submass.trans_lt small)
    exact eqn
  have prodLower : z^l ≤ ∏ i : Fin l,ordCompl[2] (R (some i)) := by
    simpa using Finset.prod_le_prod' (s:=univ) (f:=fun _ : Fin l => z) (g:=fun i => ordCompl[2] (R (some i))) (fun i _ => pay i)
  have v := congrArg (fun n : ℕ => ordCompl[2] n) tot
  change ordCompl[2] (∏ i,R i) = ordCompl[2] (2^h*c) at v
  rw [odd_part_prod,Fintype.prod_option,Nat.ordCompl_self_pow_mul c h Nat.prime_two] at v
  have lef : (∏ i : Fin l,ordCompl[2] (R (some i))) ≤ ordCompl[2] c := by
    rw [←v]
    exact Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos 2 (posR none))
  exact prodLower.trans (lef.trans (Nat.div_le_self _ _))

end UnitaryCoreBound

/- Prime-power multiplicities in the binary exponent for a general repeated odd core. -/

namespace UnitaryMultiplicity
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance two_dvd_of_isUnitaryPerfect)

def repeatedCore (n : ℕ) : ℕ :=
  ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p≠1),p^n.factorization p

private theorem ordinary_mass {P : Finset ℕ} {a S c : ℕ} (pr : ∀ p ∈ P, p.Prime)
    (big : 2^a*c < S) (E : S*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p)) :
    (∏ p ∈ P,(1+1/(p:ℚ)))<2 := by
  have pn : 0<∏ p ∈ P,p := prod_pos fun p hp => (pr p hp).pos
  have nd : (∏ p ∈ P,(p+1))<2*(∏ p ∈ P,p) := by
    by_contra! long
    have h := Nat.mul_le_mul_left S long
    have g := Nat.mul_lt_mul_of_pos_right (show 2^(a+1)*c < 2*S by rw [pow_succ]; nlinarith) pn
    rw [E] at h
    nlinarith only [h,g]
  have pq : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have rat : (∏ p ∈ P,(1+1/(p:ℚ))) = (∏ p ∈ P,((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pos : (0:ℚ)<p := by exact_mod_cast (pr p hp).pos
    field_simp
  rw [rat,div_lt_iff₀ pq]
  have cast := (show ((∏ p ∈ P,(p+1) : ℕ):ℚ)<(2*(∏ p ∈ P,p) : ℕ) by exact_mod_cast nd)
  push_cast at cast
  exact cast

theorem core_tower {n q l z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cls : padicValNat 2 n % 4 = 2) (pq : q.Prime) (big : 5 ≤ q)
    (least : ∀ r, r∣repeatedCore n → 1<r → z≤r)
    (top : q^(2*l+1)∣padicValNat 2 n) : z^l ≤ repeatedCore n := by
  classical
  let Q := n.primeFactors.erase 2
  let N := Q.filter (fun p => n.factorization p≠1)
  let P := Q.filter (fun p => p∉N)
  let b := ∏ p ∈ N,(1+p^n.factorization p)
  let a := n.factorization 2
  have sq : ∀ p ∈ n.primeFactors, p≠2 → p∉N → n.factorization p=1 := by
    intro p hp h2 h
    by_contra ne
    exact h (mem_filter.mpr ⟨mem_erase.mpr ⟨h2,hp⟩,ne⟩)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) sq
  have same : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
  rw [same] at E
  change ((2^a+1)*b)*(∏ p ∈ P,(p+1)) = 2^(a+1)*repeatedCore n*(∏ p ∈ P,p) at E
  have hN (p : ℕ) (hp : p∈N) := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (mem_filter.mp hp).1)
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (mem_filter.mp hp).1),
      Finset.ne_of_mem_erase (mem_filter.mp hp).1⟩
  have pos : 0<repeatedCore n := prod_pos fun p hp => pow_pos (hN p hp).pos _
  have cb : repeatedCore n ≤ b := Finset.prod_le_prod' (fun p _ => by omega)
  have size : 2^a*repeatedCore n < (2^a+1)*b := by
    have p : 0<b := by omega
    calc _ ≤ 2^a*b := Nat.mul_le_mul_left _ cb
         _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) p
  apply UnitaryCoreBound.tower_bound pos least pr (dvd_mul_right (2^a+1) b) E
    (ordinary_mass (fun p hp => (pr p hp).1) size E)
  · simpa only [a,Nat.factorization_def n Nat.prime_two] using cls
  · exact pq
  · exact big
  · simpa only [a,Nat.factorization_def n Nat.prime_two] using top

/-- In particular, the bound is uniform in the choice of prime q ≥ 5. -/
theorem bound_by_core {n q l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cls : padicValNat 2 n % 4 = 2) (pq : q.Prime) (big : 5 ≤ q)
    (top : q^(2*l+1)∣padicValNat 2 n) : 2^l ≤ repeatedCore n :=
  core_tower hn cls pq big (fun _ _ h => h) top

/-- For a single repeated odd prime z of exponent e, q^(2e+3) cannot divide the binary exponent. -/
theorem prime_power_core {n q z e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cls : padicValNat 2 n % 4 = 2) (pq : q.Prime) (big : 5 ≤ q)
    (pz : z.Prime) (core : repeatedCore n=z^e) :
    ¬ q^(2*e+3) ∣ padicValNat 2 n := by
  intro hd
  have least (r : ℕ) (dv : r∣repeatedCore n) (hr : 1<r) : z≤r := by
    rw [core] at dv
    have pf := Nat.minFac_prime (show r≠1 by omega)
    have same := (Nat.prime_dvd_prime_iff_eq pf pz).mp (pf.dvd_of_dvd_pow ((Nat.minFac_dvd r).trans dv))
    exact same ▸ Nat.le_of_dvd (by omega) (Nat.minFac_dvd r)
  have bound := core_tower (l:=e+1) hn cls pq big least
    (by simpa only [show 2*(e+1)+1=2*e+3 by omega] using hd)
  rw [core] at bound
  exact (not_le_of_gt (Nat.pow_lt_pow_right pz.one_lt (Nat.lt_succ_self e))) bound

end UnitaryMultiplicity
