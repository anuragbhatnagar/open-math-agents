import Mathlib

/-!
# Sparse pencils through any real point outside a bounded integer cubic
For every fixed B and positive δ and all sufficiently large n, a graph line
through a fixed real point outside the chosen support can meet the points
(a,a³), |a| ≤ nᴮ, a ∈ ℤ, in at least three points for fewer than δn distinct
lines. No height or rationality assumption is made on the center.

The final theorem specializes this to the sparse triple-column step of
Erdős 101. A selected line has one point in a marked column and three
in the cubic support. Every marked point then has degree less than δn.
Related reduction: https://github.com/lefttosolve2/open-math-agents/pull/68432
-/

namespace CubicSecants
open Finset
open scoped Classical

private theorem integral_slope (l : ℝ × ℝ) (a b : ℤ) (hne : a ≠ b)
    (ha : (a:ℝ)^3 = l.1*(a:ℝ)+l.2) (hb : (b:ℝ)^3 = l.1*(b:ℝ)+l.2) :
    ∃ m : ℤ, (m:ℝ)=l.1 := by
  refine ⟨a^2+a*b+b^2,?_⟩
  push_cast
  have ne : (a:ℝ)-(b:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply mul_right_cancel₀ ne
  calc
    ((a:ℝ)^2 + a*b + b^2) * (a-b) = (a:ℝ)^3 - (b:ℝ)^3 := by ring
    _ = l.1 * (a-b) := by rw [ha,hb]; ring

private theorem signed_divisor (u v a : ℤ) (l : ℝ × ℝ) (m : ℤ) (hm : (m:ℝ)=l.1)
    (hq : (v:ℝ) = l.1*(u:ℝ)+l.2) (ha : (a:ℝ)^3 = l.1*(a:ℝ)+l.2) :
    u-a ∣ u^3-v := by
  refine ⟨u^2+u*a+a^2-m, ?_⟩
  have eqR : (v:ℝ) - (a:ℝ)^3 = (m:ℝ)*((u:ℝ)-a) := by rw [hm,hq,ha]; ring
  have eq : v-a^3=m*(u-a) := by exact_mod_cast eqR
  linear_combination -eq

/-- All upper and lower signed divisors of u³-v account for the entire set of
cubic points hit by the lines. Distinct lines through (u,v) have disjoint
cubic supports when v differs from u³. -/
theorem cubic_secant_budget (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ)
    (off : u^3 ≠ v) (through : ∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2)
    (three : ∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) :
    3*L.card ≤ 2*(u^3-v).natAbs.divisors.card := by
  classical
  let F := fun l : ℝ × ℝ => U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)
  let D := (u^3-v).natAbs.divisors
  have reserve : L.biUnion F ⊆ (D.image fun (d : ℕ) => u+(d:ℤ)) ∪ (D.image fun (d : ℕ) => u-(d:ℤ)) := by
    intro a ha
    obtain ⟨l,hl,ha⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1<3) (three l hl))
    obtain ⟨m,hm⟩ := integral_slope l b c ne (mem_filter.mp hb).2 (mem_filter.mp hc).2
    obtain ⟨q, hq⟩ := signed_divisor u v a l m hm (through l hl) (mem_filter.mp ha).2
    have hd : (u-a).natAbs ∈ D := Nat.mem_divisors.mpr ⟨⟨q.natAbs,by rw [hq,Int.natAbs_mul]⟩,
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr off)⟩
    by_cases le : u ≤ a
    · exact mem_union_left _ (mem_image.mpr ⟨(u-a).natAbs,hd,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(u-a).natAbs,hd,by omega⟩)
  have dis : (L : Set (ℝ × ℝ)).PairwiseDisjoint F := by
    intro l hl m hm ne
    apply disjoint_left.mpr
    intro a hal ham
    have xl := (mem_filter.mp hal).2
    have xm := (mem_filter.mp ham).2
    have ul := through l hl
    have um := through m hm
    have neq : (u:ℝ)-(a:ℝ)≠0 := by
      apply sub_ne_zero.mpr
      intro h
      have e : u=a := by exact_mod_cast h
      subst a
      apply off
      exact_mod_cast xl.trans ul.symm
    have slopes : l.1=m.1 := by
      apply mul_right_cancel₀ neq
      calc
        l.1*((u:ℝ)-a) = (v:ℝ)-(a:ℝ)^3 := by rw [xl,ul]; ring
        _ = m.1*((u:ℝ)-a) := by rw [xm,um]; ring
    exact ne (Prod.ext slopes (by rw [slopes] at ul; linarith))
  calc
    3*L.card = ∑ _l ∈ L, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ L, (F l).card := sum_le_sum fun l hl => three l hl
    _ = (L.biUnion F).card := (card_biUnion dis).symm
    _ ≤ _ := (card_le_card reserve).trans <| (card_union_le ..).trans <| by
      have hp : (D.image fun (d : ℕ) => u+(d:ℤ)).card ≤ D.card := card_image_le
      have hn : (D.image fun (d : ℕ) => u-(d:ℤ)).card ≤ D.card := card_image_le
      change _ ≤ 2*D.card
      omega

end CubicSecants

namespace CubicSecants
open Finset Filter

private theorem polynomial_absorption (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^k ≤ C*2^e := by
  have asym := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) k
    (by norm_num : (1:ℝ)<2)).bound zero_lt_one
  obtain ⟨M, hM⟩ := eventually_atTop.1 asym
  refine ⟨(M+2)^k+2, by omega, ?_⟩
  intro e
  by_cases h : M ≤ e+1
  · have h' := hM (e+1) h
    change ‖((e+1:ℕ):ℝ)^k‖ ≤ 1*‖(2:ℝ)^(e+1)‖ at h'
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h'
    have hn : (e+1)^k ≤ 2^(e+1) := by exact_mod_cast h'
    rw [pow_succ, Nat.mul_comm] at hn
    exact hn.trans (Nat.mul_le_mul_right _ (by omega))
  · have hp : (e+1)^k ≤ (M+2)^k := Nat.pow_le_pow_left (by omega) _
    have hpos : 0 < 2^e := by positivity
    exact hp.trans ((by omega : (M+2)^k ≤ (M+2)^k+2).trans
      (Nat.le_mul_of_pos_right _ hpos))

/-- Each fixed positive power of the divisor count is bounded by a constant
times the input. The constant is independent of its factorization. -/
theorem divisor_powers (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 →
    n.divisors.card^k ≤ C*n := by
  classical
  obtain ⟨c, hc, exps⟩ := polynomial_absorption k
  refine ⟨c^(2^k), ?_⟩
  intro n hn
  let bound (p : ℕ) := if p < 2^k then c else 1
  have component (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^k ≤ bound p * p^n.factorization p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    change (e+1)^k ≤ bound p * p^e
    by_cases small : p < 2^k
    · simpa [bound,small] using (exps e).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left prime.two_le e))
    · simp only [bound,if_neg small,one_mul]
      have ee : e+1 ≤ 2^e := by
        induction e with
        | zero => decide
        | succ e ih => rw [pow_succ]; omega
      calc
        (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left ee _
        _ = (2^k)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ p^e := Nat.pow_le_pow_left (Nat.le_of_not_gt small) _
  have coeff : (∏ p ∈ n.primeFactors, bound p) ≤ c^(2^k) := by
    let t := n.primeFactors.filter (fun p => p < 2^k)
    have hcard : t.card ≤ 2^k := by
      have ht : t ⊆ range (2^k) := fun _ h => mem_range.mpr (mem_filter.mp h).2
      simpa using card_le_card ht
    have eq : (∏ p ∈ n.primeFactors, bound p) = ∏ _p ∈ t, c := by
      change _ = ∏ _p ∈ n.primeFactors.filter (fun p => p<2^k), c
      rw [Finset.prod_filter]
    rw [eq,prod_const]
    exact Nat.pow_le_pow_right hc hcard
  calc
    n.divisors.card^k = ∏ p ∈ n.primeFactors, (n.factorization p+1)^k := by
      rw [Nat.card_divisors hn,prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (bound p * p^n.factorization p) := prod_le_prod' component
    _ = (∏ p ∈ n.primeFactors, bound p)*n := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n coeff

end CubicSecants

namespace CubicSecants
open Finset

/-- For every integer B and positive J, a single off-cubic center whose
vertical displacement from y = x³ is at most n^B lies on fewer than n/J
three-point secants of the integer cubic once n is large enough. -/
theorem few_secants_of_polynomial_height (B J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ),
      u^3 ≠ v → (u^3-v).natAbs ≤ n^B →
      (∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) →
      J*L.card < n := by
  obtain ⟨C,hC⟩ := divisor_powers (B+1)
  let A := (2*J)^(B+1)*C
  refine ⟨A+1, ?_⟩
  intro n hn U L u v hoff hheight hthrough hthree
  let d := (u^3-v).natAbs
  have hd : d ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hoff)
  have sec := cubic_secant_budget U L u v hoff hthrough hthree
  change 3*L.card ≤ 2*d.divisors.card at sec
  by_contra! contra
  have hL : L.card ≤ 2*d.divisors.card := by omega
  have hN : n ≤ (2*J)*d.divisors.card := by
    calc
      n ≤ J*L.card := contra
      _ ≤ J*(2*d.divisors.card) := Nat.mul_le_mul_left J hL
      _ = _ := by ring
  have bound : n^(B+1) ≤ A*n^B := calc
    n^(B+1) ≤ ((2*J)*d.divisors.card)^(B+1) := Nat.pow_le_pow_left hN _
    _ = (2*J)^(B+1)*d.divisors.card^(B+1) := mul_pow _ _ _
    _ ≤ (2*J)^(B+1)*(C*n^B) := Nat.mul_le_mul_left _ ((hC d hd).trans (Nat.mul_le_mul_left _ hheight))
    _ = A*n^B := by simp only [A]; ring
  rw [pow_succ,mul_comm (n^B) n] at bound
  have np : 0<n := by omega
  have h := Nat.le_of_mul_le_mul_right bound (pow_pos np _)
  omega

/-- Real-density version of the same estimate, uniform in the cubic support. -/
theorem secants_sublinear (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v : ℤ),
      u^3 ≠ v → (u^3-v).natAbs ≤ n^B →
      (∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) →
      (L.card : ℝ) < δ*n := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/δ)
  have hscale : 1 ≤ δ*J := by
    have h := (div_lt_iff₀ hδ).mp hJ
    linarith
  obtain ⟨N,hN⟩ := few_secants_of_polynomial_height B J
  refine ⟨N, ?_⟩
  intro n hn U L u v hoff hheight hthrough hthree
  have small := hN n hn U L u v hoff hheight hthrough hthree
  have realLt : (J:ℝ)*L.card<n := by exact_mod_cast small
  have hs := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg L.card : (0:ℝ)≤_)
  nlinarith [mul_lt_mul_of_pos_left realLt hδ]

end CubicSecants

namespace CubicSecants
open Finset

/-- Clear the denominators in both coordinates using (x,y) ↦ (d*x,d³*y),
which preserves the cubic and the incidence of its chords. -/
theorem rational_secants_sublinear (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (u v d : ℤ),
      d ≠ 0 → u^3 ≠ d^2*v → (u^3-d^2*v).natAbs ≤ n^B →
      (∀ l ∈ L, (v:ℝ)=l.1*(u:ℝ)+l.2*(d:ℝ)) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3 = l.1*(a:ℝ)+l.2)).card) →
      (L.card : ℝ) < δ*n := by
  classical
  obtain ⟨N,hN⟩ := secants_sublinear B δ hδ
  refine ⟨N,?_⟩
  intro n hn U L u v d hd hoff hheight hthrough three
  let T (l:ℝ × ℝ) : ℝ × ℝ := ((d:ℝ)^2*l.1,(d:ℝ)^3*l.2)
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have inj : Function.Injective T := by
    intro l m h
    exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hdR) (congrArg Prod.fst h))
      (mul_left_cancel₀ (pow_ne_zero 3 hdR) (congrArg Prod.snd h))
  let g (a : ℤ) := d*a
  have gi : Function.Injective g := fun _ _ h => mul_left_cancel₀ hd h
  have pass (t) (ht : t ∈ L.image T) : ((d^2*v : ℤ):ℝ) = t.1*(u:ℝ)+t.2 := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    dsimp [T]
    push_cast
    rw [hthrough l hl]
    ring
  have hit (t) (ht : t ∈ L.image T) :
      3 ≤ ((U.image g).filter (fun (a:ℤ) => (a:ℝ)^3=t.1*(a:ℝ)+t.2)).card := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    apply (three l hl).trans
    apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨hU,hline⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_image_of_mem g hU,?_⟩
      dsimp [T,g]
      push_cast
      rw [mul_pow,hline]
      ring
    · exact gi.injOn
  simpa only [card_image_of_injective _ inj] using
    hN n hn (U.image g) (L.image T) u (d^2*v) hoff hheight pass hit

end CubicSecants

namespace CubicSecants
open Finset

private theorem bounded_coefficients (U : Finset ℤ) (H : ℕ) (bound : ∀ a ∈ U, a.natAbs ≤ H)
    (l : ℝ × ℝ) (three : 3 ≤ (U.filter (fun (a:ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card) :
    ∃ s t : ℤ, (s:ℝ)=l.1 ∧ (t:ℝ)=l.2 ∧ s.natAbs ≤ 3*H^2 ∧ t.natAbs ≤ 4*H^3 := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1<3) three)
  obtain ⟨haA,haL⟩ := mem_filter.mp ha
  obtain ⟨hbA,hbL⟩ := mem_filter.mp hb
  let s := a^2+a*b+b^2
  let t := a^3-s*a
  have slope : (s:ℝ)=l.1 := by
    have hn : (a:ℝ)-(b:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    apply mul_right_cancel₀ hn
    dsimp [s]
    push_cast
    linear_combination haL - hbL
  have intercept : (t:ℝ)=l.2 := by dsimp [t]; push_cast; rw [slope,haL]; ring
  have ha := bound a haA
  have hb := bound b hbA
  have hs : s.natAbs ≤ 3*H^2 := by
    have h1 := Int.natAbs_add_le (a^2+a*b) (b^2)
    have h2 := Int.natAbs_add_le (a^2) (a*b)
    rw [Int.natAbs_pow] at h1
    rw [Int.natAbs_pow,Int.natAbs_mul] at h2
    dsimp [s]
    nlinarith [Nat.pow_le_pow_left ha 2, Nat.pow_le_pow_left hb 2, Nat.mul_le_mul ha hb]
  refine ⟨s,t,slope,intercept,hs,?_⟩
  have h3 := Int.natAbs_sub_le (a^3) (s*a)
  rw [Int.natAbs_pow,Int.natAbs_mul] at h3
  dsimp [t]
  nlinarith [Nat.pow_le_pow_left ha 3, Nat.mul_le_mul hs ha]

/-- Two different three-point chords already determine rational coordinates
for their intersection. This bound only depends on their cubic support. -/
private theorem bounded_center (U : Finset ℤ) (H : ℕ) (bound : ∀ a ∈ U, a.natAbs ≤ H)
    (l m : ℝ × ℝ) (ne : l≠m) (x y : ℝ) (hl : y=l.1*x+l.2) (hm : y=m.1*x+m.2)
    (tl : 3 ≤ (U.filter (fun (a:ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card)
    (tm : 3 ≤ (U.filter (fun (a:ℤ) => (a:ℝ)^3=m.1*(a:ℝ)+m.2)).card) :
    ∃ d u v : ℤ, d≠0 ∧ (u:ℝ)=(d:ℝ)*x ∧ (v:ℝ)=(d:ℝ)*y ∧
      (u^3-d^2*v).natAbs ≤ 2240*H^9 := by
  obtain ⟨s,t,hs,ht,sb,tb⟩ := bounded_coefficients U H bound l tl
  obtain ⟨z,w,hz,hw,zb,wb⟩ := bounded_coefficients U H bound m tm
  let d := s-z
  let u := w-t
  let v := s*u+t*d
  have hd : d ≠ 0 := by
    intro h
    have e : s=z := sub_eq_zero.mp h
    have same : l.1=m.1 := hs.symm.trans (e ▸ hz)
    exact ne (Prod.ext same (by rw [same] at hl; linarith))
  have hu : (u:ℝ)=(d:ℝ)*x := by
    dsimp [u,d]; push_cast; rw [ht,hw,hs,hz]; linarith
  have hv : (v:ℝ)=(d:ℝ)*y := by
    dsimp [v]; push_cast; rw [hs,ht,hu,hl]; ring
  have db : d.natAbs ≤ 6*H^2 := by
    exact (Int.natAbs_sub_le _ _).trans (by omega)
  have ub : u.natAbs ≤ 8*H^3 := by
    exact (Int.natAbs_sub_le _ _).trans (by omega)
  have vb : v.natAbs ≤ 48*H^5 := by
    have b := Int.natAbs_add_le (s*u) (t*d)
    simp only [Int.natAbs_mul] at b
    dsimp [v]
    nlinarith [Nat.mul_le_mul sb ub,Nat.mul_le_mul tb db]
  refine ⟨d,u,v,hd,hu,hv,?_⟩
  have b := Int.natAbs_sub_le (u^3) (d^2*v)
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at b
  nlinarith [Nat.pow_le_pow_left ub 3, Nat.mul_le_mul (Nat.pow_le_pow_left db 2) vb]

/-- For bounded-height integer points on the cubic the center may be *any*
off-cubic real point. With one chord the estimate is immediate; with two,
the center inherits a polynomial height from the cubic points alone. -/
theorem real_center_sublinear (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (x y : ℝ),
      x^3 ≠ y → (∀ a ∈ U, a.natAbs ≤ n^B) →
      (∀ l ∈ L, y=l.1*x+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card) →
      (L.card : ℝ) < δ*n := by
  classical
  obtain ⟨N,hN⟩ := rational_secants_sublinear (9*B+12) δ hδ
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  refine ⟨max (max N K) 2, ?_⟩
  intro n hn U L x y off b through three
  have nn : N ≤ n := le_trans (le_max_left ..) (le_trans (le_max_left ..) hn)
  by_cases two : 1 < L.card
  · obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp two
    obtain ⟨d,u,v,hd,hu,hv,gap⟩ := bounded_center U (n^B) b l m ne x y
      (through l hl) (through m hm) (three l hl) (three m hm)
    have realD : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    have off' : u^3 ≠ d^2*v := by
      intro e
      have e' : (u:ℝ)^3=(d:ℝ)^2*(v:ℝ) := by exact_mod_cast e
      rw [hu,hv,mul_pow] at e'
      apply off
      apply mul_left_cancel₀ (pow_ne_zero 3 realD)
      calc
        (d:ℝ)^3*x^3 = (d:ℝ)^2*((d:ℝ)*y) := e'
        _ = (d:ℝ)^3*y := by ring
    have n2 : 2 ≤ n := (le_max_right ..).trans hn
    have pow12 : 2240 ≤ n^12 := (by decide : 2240 ≤ 2^12).trans (Nat.pow_le_pow_left n2 _)
    have height : (u^3-d^2*v).natAbs ≤ n^(9*B+12) := by
      rw [pow_add, Nat.mul_comm 9 B,pow_mul]
      exact gap.trans (by rw [Nat.mul_comm 2240]; exact Nat.mul_le_mul_left _ pow12)
    apply hN n nn U L u v d hd off' height _ three
    intro t ht
    rw [hu,hv,through t ht]; ring
  · have nk : K ≤ n := (le_max_right N K).trans ((le_max_left ..).trans hn)
    have scale := (div_lt_iff₀ hδ).mp hK
    have small : (L.card:ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_not_gt two)
    have re : (K:ℝ) ≤ n := by exact_mod_cast nk
    nlinarith [mul_le_mul_of_nonneg_left re hδ.le]

end CubicSecants

namespace CubicSecants
open Finset Polynomial

private theorem no_fourth_cubic_point (U : Finset ℤ) (x m b : ℝ)
    (center : x^3=m*x+b) (outside : ∀ a ∈ U, (a:ℝ)≠x) :
    (U.filter (fun (a:ℤ) => (a:ℝ)^3=m*(a:ℝ)+b)).card ≤ 2 := by
  classical
  let P : ℝ[X] := X^3 - (C m * X + C b)
  have low : (C m * X + C b).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by compute_degree) (by compute_degree; decide))
  have deg : P.natDegree = 3 := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  have nonzero : P ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  let V := U.filter (fun (a:ℤ) => (a:ℝ)^3=m*(a:ℝ)+b)
  let W := V.image (fun a : ℤ => (a:ℝ))
  have xout : x ∉ W := by
    intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact outside a (mem_filter.mp ha).1 e
  have wi : W.card = V.card := card_image_of_injective _ Int.cast_injective
  have cap : (insert x W).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    apply (mem_roots nonzero).mpr
    change P.eval a = 0
    rcases mem_insert.mp ha with rfl | hW
    · simp [P,center]
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hW
      simpa only [P,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,sub_eq_zero] using (mem_filter.mp hz).2
  rw [card_insert_of_notMem xout,wi,deg] at cap
  change V.card ≤ 2
  omega

/-- With bounded cubic abscissas any point of the real plane outside the
chosen finite support lies on o(n) three-point secants, uniformly in that
point and in the support. The center can lie on the real cubic itself. -/
theorem exterior_center_sublinear (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (U : Finset ℤ) (L : Finset (ℝ × ℝ)) (x y : ℝ),
      (∀ a ∈ U, (a:ℝ) ≠ x ∨ (a:ℝ)^3 ≠ y) → (∀ a ∈ U, a.natAbs ≤ n^B) →
      (∀ l ∈ L, y=l.1*x+l.2) →
      (∀ l ∈ L, 3 ≤ (U.filter (fun (a : ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)).card) →
      (L.card : ℝ) < δ*n := by
  classical
  obtain ⟨N,hN⟩ := real_center_sublinear B δ hδ
  refine ⟨max N 1, ?_⟩
  intro n hn U L x y outside height through three
  by_cases off : x^3 ≠ y
  · exact hN n ((le_max_left ..).trans hn) U L x y off height through three
  · have eq : x^3=y := not_ne_iff.mp off
    have none : L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      have small := no_fourth_cubic_point U x l.1 l.2 (eq.trans (through l hl)) (by
        intro a ha e
        rcases outside a ha with diff | diff
        · exact diff e
        · exact diff (e ▸ eq))
      exact (by omega : ¬ (3 : ℕ) ≤ 2) ((three l hl).trans small)
    rw [none,card_empty,Nat.cast_zero]
    have pos : 0<n := by have := (le_max_right N 1).trans hn; omega
    exact mul_pos hδ (Nat.cast_pos.mpr pos)

end CubicSecants

namespace CubicSecants
open Finset

/-- In the residual triple-column model, if points outside the chosen
columns lie on the bounded integer cubic, every marked point has sublinear
degree. The estimate is uniform over all real marked points, even if the
marked point lies on the real cubic. -/
theorem sparse_columns_on_integer_cubic (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ) (U : Finset ℤ),
      (∀ a ∈ U, a.natAbs ≤ n^B) →
      (∀ p ∈ S, p.1 ∉ D → ∃ a ∈ U, p=((a:ℝ),(a:ℝ)^3)) →
      (∀ l ∈ L, (S.filter (fun p => p.2=l.1*p.1+l.2)).card=4) →
      (∀ l ∈ L, (S.filter (fun p => p.1 ∈ D ∧ p.2=l.1*p.1+l.2)).card=1) →
      ∀ q : ℝ × ℝ, q.1 ∈ D →
        ((L.filter (fun l => q.2=l.1*q.1+l.2)).card : ℝ) < δ*n := by
  classical
  obtain ⟨N,ext⟩ := exterior_center_sublinear B δ hδ
  refine ⟨N,?_⟩
  intro n hn S L D U height support four one q marked
  let V := U.filter (fun (a:ℤ) => (a:ℝ) ∉ D)
  let M := L.filter (fun l => q.2=l.1*q.1+l.2)
  apply ext n hn V M q.1 q.2
  · intro a ha
    exact Or.inl (fun e => (mem_filter.mp ha).2 (e ▸ marked))
  · intro a ha
    exact height a (mem_filter.mp ha).1
  · intro l hl
    exact (mem_filter.mp hl).2
  · intro l hl
    have hlL : l ∈ L := (mem_filter.mp hl).1
    let F := S.filter (fun p => p.2=l.1*p.1+l.2)
    let R := F.filter (fun p => p.1 ∈ D)
    let W := F.filter (fun p => p.1 ∉ D)
    have f4 : F.card = 4 := four l hlL
    have r1 : R.card = 1 := by
      simpa [R,F,filter_filter,and_comm] using one l hlL
    have w3 : W.card = 3 := by
      have h := Finset.card_filter_add_card_filter_not (s:=F) (fun p => p.1∈D)
      change R.card+W.card=F.card at h
      omega
    let T := V.filter (fun (a:ℤ) => (a:ℝ)^3=l.1*(a:ℝ)+l.2)
    have inc : W ⊆ T.image (fun (a:ℤ) => ((a:ℝ),(a:ℝ)^3)) := by
      intro p hp
      obtain ⟨hpF,notD⟩ := mem_filter.mp hp
      obtain ⟨hpS,eq⟩ := mem_filter.mp hpF
      obtain ⟨a,ha,rfl⟩ := support p hpS notD
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨ha,notD⟩,eq⟩,rfl⟩
    have size : W.card ≤ T.card := (card_le_card inc).trans card_image_le
    rw [w3] at size
    exact size

end CubicSecants
