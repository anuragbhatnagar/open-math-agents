import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
A finite-shell estimate for the normalized unitary-perfect-number balance.
The forest and gcd-budget arguments are due to @tctx (Left to Solve note
281889), using the supplier observation of @adammcarter. The earlier paper
bound and @tctx's concurrent Lean proof (note 296641) count all exponents up
to s+1. Here marked shifts cost prime factors with multiplicity, and each
pure leaf uses an exponent e for which 2^e-1 is prime. The resulting
reciprocal and logarithmic tails are uniform even as the core varies with
bounded prime multiplicity.

The second import is @ubuwaits's merged reduction
`reductions/Erdos1052.erdos_1052.R2.lean` (#5438), under the module name
assigned by the Left to Solve checker. Pinned Lean 4.33.1.
-/
namespace Erdos1052Shell

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private def Edge (P : Finset ℕ) (r p : ℕ) : Prop :=
  r ∈ P ∧ p ∈ P ∧ r ∣ p + 1

private theorem edge_gap {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {r p : ℕ} (h : Edge P r p) : r < p ∧ 2 * (r - 1) ≤ p - 1 := by
  obtain ⟨hr, hp, hd⟩ := h
  have hrp := pr r hr
  have hpp := pr p hp
  have hcop := Nat.coprime_two_left.mpr (hrp.1.odd_of_ne_two hrp.2)
  have heven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two hpp.2
    exact ⟨k + 1, by omega⟩
  have hle := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd heven hd)
  have := hrp.1.two_le
  omega

private theorem path_gap {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {r p : ℕ} (path : Relation.ReflTransGen (Edge P) r p) :
    r ≤ p ∧ (r = p ∨ 2 * (r - 1) ≤ p - 1) := by
  induction path with
  | refl => exact ⟨le_rfl, Or.inl rfl⟩
  | tail _ edge ih =>
    have gap := edge_gap pr edge
    omega

private theorem leaf_below {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (p : ℕ) (hp : p ∈ P) :
    ∃ q ∈ P, (∀ r ∈ P, ¬ r ∣ q + 1) ∧ Relation.ReflTransGen (Edge P) q p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases e : ∃ r ∈ P, r ∣ p + 1
    · obtain ⟨r, hr, hd⟩ := e
      have edge : Edge P r p := ⟨hr, hp, hd⟩
      obtain ⟨q, hq, leaf, path⟩ := ih r (edge_gap pr edge).1 hr
      exact ⟨q, hq, leaf, path.tail edge⟩
    · exact ⟨p, hp, fun r hr hd => e ⟨r, hr, hd⟩, .refl⟩

private theorem owner {P : Finset ℕ} {b K : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (out : ∀ p ∈ P, ¬ p ∣ K)
    (supply : (∏ p ∈ P, (p + 1)) ∣ 2^b * K * ∏ p ∈ P, p) :
    Relator.RightUnique (Edge P) := by
  intro r p q ep eq
  obtain ⟨hr, hp, dp⟩ := ep
  obtain ⟨_, hq, dq⟩ := eq
  by_contra hne
  have sub : ({p, q} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have pair := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x + 1) sub
  rw [prod_pair hne] at pair
  have sq := ((mul_dvd_mul dp dq).trans pair).trans supply
  have rr := pr r hr
  rw [← mul_prod_erase P (fun p => p) hr, mul_left_comm] at sq
  have one := Nat.dvd_of_mul_dvd_mul_left rr.1.pos sq
  rcases rr.1.dvd_mul.mp one with left | right
  · rcases rr.1.dvd_mul.mp left with two | core
    · exact rr.2 ((Nat.prime_dvd_prime_iff_eq rr.1 Nat.prime_two).mp (rr.1.dvd_of_dvd_pow two))
    · exact out _ hr core
  · obtain ⟨x, hx, dx⟩ := (rr.1.prime.dvd_finsetProd_iff _).mp right
    exact (ne_of_mem_erase hx) ((Nat.prime_dvd_prime_iff_eq rr.1 (pr x (mem_of_mem_erase hx)).1).mp dx).symm

private theorem card_le_omega_prod (S : Finset ℕ) (f : ℕ → ℕ)
    (big : ∀ p ∈ S, 1 < f p) : S.card ≤ Ω (∏ p ∈ S, f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have b := big p (mem_insert_self p S)
    have rest : ∀ q ∈ S, 1 < f q := fun q hq => big q (mem_insert_of_mem hq)
    rw [card_insert_of_notMem h, prod_insert h, cardFactors_mul (by omega)
      (prod_ne_zero_iff.mpr fun q hq => by have := rest q hq; omega)]
    have := cardFactors_pos_iff_one_lt.mpr b
    have := ih rest
    omega

/-- The number of shifts that consume a factor of the core is at most Ω(K). -/
theorem mark_bound {P : Finset ℕ} {K b : ℕ} (odd : Odd K)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (out : ∀ p ∈ P, ¬ p ∣ K)
    (supply : (∏ p ∈ P, (p + 1)) ∣ 2^b * K * ∏ p ∈ P, p) :
    (P.filter (fun p => ¬ K.Coprime (p+1))).card ≤ Ω K := by
  let M := P.filter (fun p => ¬ K.Coprime (p+1))
  let F := fun p : ℕ => K.gcd (p+1)
  let G := ∏ p ∈ M, F p
  have sub : M ⊆ P := filter_subset _ _
  have lower : M.card ≤ Ω G := card_le_omega_prod M F (by
    intro p hp
    have hne : F p ≠ 1 := (mem_filter.mp hp).2
    have pos : 0 < F p := Nat.gcd_pos_of_pos_left _ odd.pos
    omega)
  have dv : G ∣ ∏ p ∈ P, (p+1) :=
    (prod_dvd_prod_of_dvd (s:=M) F (fun p => p+1) (fun p _ => Nat.gcd_dvd_right ..)).trans
      (prod_dvd_prod_of_subset _ _ (fun p => p+1) sub)
  have cop {x : ℕ} (h : K.Coprime x) : G.Coprime x :=
    Nat.coprime_prod_left_iff.mpr fun p _ => h.coprime_dvd_left (Nat.gcd_dvd_left ..)
  have cp : K.Coprime (∏ p ∈ P, p) := Nat.coprime_prod_right_iff.mpr
    fun p hp => ((pr _ hp).1.coprime_iff_not_dvd.mpr (out _ hp)).symm
  have dk : G ∣ K := (cop ((Nat.coprime_two_right.mpr odd).pow_right b)).dvd_of_dvd_mul_left
    ((cop cp).dvd_of_dvd_mul_right (dv.trans supply))
  obtain ⟨u, hu⟩ := dk
  have hn := odd.pos.ne'
  rw [hu] at hn
  have hΩ : Ω G ≤ Ω K := by
    rw [hu, cardFactors_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    omega
  exact lower.trans hΩ

/-- Prime exponents up to t whose Mersenne numbers are themselves prime. -/
def mersenneExponents (t : ℕ) : Finset ℕ :=
  t.primesLE.filter fun e => (2^e - 1 : ℕ).Prime

/-- Uniform occupancy of a dyadic shell of ordinary primes in the fixed-core balance. -/
theorem shell_bound {P : Finset ℕ} {K b : ℕ} (odd : Odd K)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (out : ∀ p ∈ P, ¬ p ∣ K)
    (supply : (∏ p ∈ P, (p + 1)) ∣ 2^b * K * ∏ p ∈ P, p) (s : ℕ) :
    (P.filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2^(s+1))).card ≤
      Ω K + (mersenneExponents (s + 1)).card := by
  classical
  let S := P.filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2^(s+1))
  let M := P.filter (fun p => ¬ K.Coprime (p+1))
  let E := mersenneExponents (s+1)
  let T := E.image (fun e => 2^e - 1)
  let f (p : ℕ) := if hp : p ∈ P then (leaf_below pr p hp).choose else p
  have spec {p : ℕ} (hp : p ∈ P) :
      f p ∈ P ∧ (∀ r ∈ P, ¬ r ∣ f p + 1) ∧ Relation.ReflTransGen (Edge P) (f p) p := by
    simpa [f, hp] using (leaf_below pr p hp).choose_spec
  have in_bound {p : ℕ} (hp : p ∈ S) : f p ∈ M ∪ T := by
    obtain ⟨hp, lo, hi⟩ := mem_filter.mp hp
    obtain ⟨hq, leaf, path⟩ := spec hp
    by_cases clean : K.Coprime (f p+1)
    · apply mem_union_right
      have cp : (f p+1).Coprime (∏ r ∈ P, r) := Nat.coprime_prod_right_iff.mpr
        fun r hr => ((pr r hr).1.coprime_iff_not_dvd.mpr (leaf r hr)).symm
      have dvd := (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hq).trans supply
      have powD := clean.symm.dvd_of_dvd_mul_right (cp.dvd_of_dvd_mul_right dvd)
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp powD
      have qeq : f p = 2^e - 1 := by omega
      have pe : (2^e - 1 : ℕ).Prime := qeq ▸ (pr _ hq).1
      have el : e ≤ s+1 := by
        by_contra! large
        have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1+1 ≤ e by omega)
        rw [pow_succ] at lt
        have pos := Nat.two_pow_pos (s+1)
        have pp := (pr _ hq).1.two_le
        have ord := (path_gap pr path).1
        omega
      have e1 : e ≠ 1 := by rintro rfl; norm_num at pe
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨el, (Nat.prime_of_pow_sub_one_prime e1 pe).2⟩, pe⟩, qeq.symm⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, clean⟩)
  have inj : (S : Set ℕ).InjOn f := by
    intro p hp q hq same
    obtain ⟨hpP, lop, hip⟩ := mem_filter.mp hp
    obtain ⟨hqP, loq, hiq⟩ := mem_filter.mp hq
    have first := (spec hpP).2.2
    rw [same] at first
    have cases := Relation.ReflTransGen.total_of_right_unique (owner pr out supply) first (spec hqP).2.2
    rw [pow_succ'] at hip hiq
    rcases cases with path | path <;> have gap := (path_gap pr path).2 <;> omega
  calc
    S.card ≤ (M ∪ T).card := card_le_card_of_injOn f (fun _ hp => in_bound hp) inj
    _ ≤ M.card + T.card := card_union_le _ _
    _ ≤ Ω K + E.card := Nat.add_le_add (mark_bound odd pr out supply) card_image_le


private theorem mersenne_step (t : ℕ) :
    (mersenneExponents (t+1)).card ≤ (mersenneExponents t).card + 1 := by
  apply (card_le_card (t := insert (t+1) (mersenneExponents t)) ?_).trans (card_insert_le ..)
  intro e he
  obtain ⟨hlim, hm⟩ := mem_filter.mp he
  obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hlim
  by_cases h : e = t+1
  · simp [h]
  · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hm⟩)

/-- Reciprocal mass beyond a dyadic cutoff, uniformly in the exponent b. -/
theorem reciprocal_tail {P : Finset ℕ} {K b : ℕ} (odd : Odd K)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (out : ∀ p ∈ P, ¬ p ∣ K)
    (supply : (∏ p ∈ P, (p + 1)) ∣ 2^b * K * ∏ p ∈ P, p) (t : ℕ) :
    (∑ p ∈ P.filter (fun p => 2^t ≤ p-1), (1 / p : ℚ)) ≤
      2 * ((Ω K + (mersenneExponents (t+1)).card + 1 : ℕ) : ℚ) / 2^t := by
  let C (s : ℕ) := Ω K + (mersenneExponents (s+1)).card
  let T (s : ℕ) := P.filter (fun p => 2^s ≤ p-1)
  let S (s : ℕ) := P.filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2^(s+1))
  have shells (s : ℕ) : (S s).card ≤ C s := shell_bound odd pr out supply s
  have step (s : ℕ) : C (s+1) ≤ C s + 1 := by dsimp [C]; have := mersenne_step (s+1); omega
  have bound (depth s : ℕ) (hmax : P.sup id < 2^(s+depth)) :
      (∑ p ∈ T s, (1 / p : ℚ)) ≤ 2 * ((C s : ℚ)+1) / 2^s := by
    induction depth generalizing s with
    | zero =>
      have empty : T s = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        obtain ⟨hpP, hlo⟩ := mem_filter.mp hp
        have up : p ≤ P.sup id := le_sup (f:=id) hpP
        simp only [Nat.add_zero] at hmax
        omega)
      rw [empty, sum_empty]
      positivity
    | succ d ih =>
      have grow : 2^s ≤ (2:ℕ)^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have split : T s = S s ∪ T (s+1) := by
        ext p
        simp only [S, T, mem_union, mem_filter]
        constructor
        · rintro ⟨hp, lo⟩
          rcases lt_or_ge (p-1) (2^(s+1)) with h | h
          · exact Or.inl ⟨hp, lo, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, lo, _⟩ | ⟨hp, hi⟩)
          · exact ⟨hp, lo⟩
          · exact ⟨hp, grow.trans hi⟩
      have disj : Disjoint (S s) (T (s+1)) := disjoint_left.mpr (by
        intro p hp hq
        exact ((mem_filter.mp hp).2.2).not_ge ((mem_filter.mp hq).2))
      have mass : (∑ p ∈ S s, (1 / p : ℚ)) ≤ (C s : ℚ)/2^s := calc
        _ ≤ ∑ _p ∈ S s, (1 : ℚ)/2^s := Finset.sum_le_sum (by
          intro p hp
          have h : 2^s ≤ p := ((mem_filter.mp hp).2.1).trans (Nat.sub_le ..)
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))
        _ = ((S s).card : ℚ) / 2^s := by simp [div_eq_mul_inv]
        _ ≤ _ := by gcongr; exact_mod_cast shells s
      have next := ih (s+1) (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hmax)
      have inc : (C (s+1) : ℚ) ≤ (C s : ℚ) + 1 := by exact_mod_cast step s
      rw [split, sum_union disj]
      apply (add_le_add mass next).trans
      rw [pow_succ]
      have pos : (0 : ℚ) < 2^s := by positivity
      field_simp
      linarith
  simpa [T, C] using bound (P.sup id + 1) t (by
    have := Nat.lt_pow_self (n:=t + (P.sup id + 1)) (by decide : 1 < 2)
    omega)

/-- Bridge to the balance written in the team's reduction R2.H2. The estimate
also holds without its lower bounds on the exponent and support size. -/
theorem of_fixed_core_test {P : Finset ℕ} {a K u : ℕ} (odd : Odd K)
    (rangeP : P ⊆ Icc 3 u)
    (pr : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ 2^a * K)
    (bal : u * (∏ p ∈ P, (1+p)) = (2 * (2^a * K)) * ∏ p ∈ P, p) (s : ℕ) :
    (P.filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2^(s+1))).card ≤
        Ω K + (mersenneExponents (s+1)).card ∧
    (∑ p ∈ P.filter (fun p => 2^s ≤ p-1), (1 / p : ℚ)) ≤
        2 * ((Ω K + (mersenneExponents (s+1)).card + 1 : ℕ) : ℚ) / 2^s := by
  have prime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
    ⟨(pr p hp).1, by have := (mem_Icc.mp (rangeP hp)).1; omega⟩
  have outside (p : ℕ) (hp : p ∈ P) : ¬ p ∣ K := fun d => (pr _ hp).2 (dvd_mul_of_dvd_right d _)
  have dv : (∏ p ∈ P, (p+1)) ∣ 2^(a+1)*K*(∏ p ∈ P, p) := by
    rw [pow_succ', mul_assoc 2 (2^a) K, ← bal]
    simpa only [Nat.add_comm 1] using dvd_mul_left (∏ p ∈ P, (1+p)) u
  exact ⟨shell_bound odd prime outside dv s, reciprocal_tail odd prime outside dv s⟩


/-- Odd prime factors of n occurring to the first power. -/
def ordinary (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1

/-- Product of the full repeated odd prime powers of n. -/
def oddCore (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p

/-- Apply both bounds to the actual support of every unitary perfect number.
The decomposition and prime-factor identity used here are from @ubuwaits's
R2 reduction, incorporating @adammcarter's divisor-sum identities. -/
theorem of_unitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ℕ) :
    ((ordinary n).filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2^(s+1))).card ≤
        Ω (oddCore n) + (mersenneExponents (s+1)).card ∧
    (∑ p ∈ (ordinary n).filter (fun p => 2^s ≤ p-1), (1 / p : ℚ)) ≤
        2 * ((Ω (oddCore n) + (mersenneExponents (s+1)).card + 1 : ℕ) : ℚ) / 2^s := by
  let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have core : (oddCore n).primeFactors = V :=
    OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart (filter_subset _ _)
  obtain ⟨odd, _, S, bounds, spr, bal, repr, _⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  have same : S = ordinary n := by
    ext p
    constructor
    · intro hp
      obtain ⟨pp, outside⟩ := spr p hp
      have pn : p ∣ n := repr ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hp) _
      have pm := Nat.mem_primeFactors.mpr ⟨pp, pn, hn.2.ne'⟩
      have ne : p ≠ 2 := by have := (mem_Icc.mp (bounds hp)).1; omega
      refine mem_filter.mpr ⟨pm, ne, ?_⟩
      by_contra he
      have hk : p ∈ (oddCore n).primeFactors := core ▸ mem_filter.mpr ⟨pm, ne, he⟩
      exact outside (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hk) _)
    · intro hp
      obtain ⟨pm, ne, once⟩ := mem_filter.mp hp
      have pp := Nat.prime_of_mem_primeFactors pm
      have pn := Nat.dvd_of_mem_primeFactors pm
      rw [repr] at pn
      rcases pp.dvd_mul.mp pn with hb | hS
      · rcases pp.dvd_mul.mp hb with two | hK
        · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two))).elim
        · have hk : p ∈ (oddCore n).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨pp, hK, odd.pos.ne'⟩
          rw [core] at hk
          exact ((mem_filter.mp hk).2.2 once).elim
      · obtain ⟨q, hq, hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp hS
        exact ((Nat.prime_dvd_prime_iff_eq pp (spr q hq).1).mp hd).symm ▸ hq
  exact same ▸ of_fixed_core_test odd bounds spr bal s

/-- A certified truncation error for the logarithm of the ordinary Euler product. -/
theorem log_euler_tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    Real.log (∏ p ∈ (ordinary n).filter (fun p => 2^t ≤ p-1), (1 + 1 / p : ℝ)) ≤
        2 * ((Ω (oddCore n) + (mersenneExponents (t+1)).card + 1 : ℕ) : ℝ) / 2^t := by
  let T := (ordinary n).filter (fun p => 2^t ≤ p-1)
  have nonzero (p : ℕ) (_ : p ∈ T) : (1 + 1 / p : ℝ) ≠ 0 := by positivity
  rw [Real.log_prod nonzero]
  calc
    _ ≤ ∑ p ∈ T, (1 / p : ℝ) := Finset.sum_le_sum (by
      intro p hp
      have h := Real.log_le_sub_one_of_pos (x := (1 + 1 / p : ℝ)) (by positivity)
      linarith)
    _ ≤ _ := by
      have h := (Rat.cast_le (K := ℝ)).2 (of_unitaryPerfect hn t).2
      push_cast at h ⊢
      exact h

set_option maxRecDepth 8192 in
/-- Numerical instance for the odd core 5^4 at cutoff 1024. -/
theorem core625_at_1024 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : oddCore n = 625) :
    ((ordinary n).filter (fun p => 1024 ≤ p-1 ∧ p-1 < 2048)).card ≤ 8 ∧
    (∑ p ∈ (ordinary n).filter (fun p => 1024 ≤ p-1), (1 / p : ℚ)) ≤ 9/512 := by
  have h := of_unitaryPerfect hn 10
  rw [hc] at h
  have hM : (mersenneExponents 11).card = 4 := by decide +kernel
  have hK : Ω 625 = 4 := cardFactors_apply_prime_pow (k := 4) (by decide : Nat.Prime 5)
  norm_num [hM, hK] at h
  simpa only [one_div] using h

end Erdos1052Shell

#print axioms Erdos1052Shell.of_fixed_core_test
#print axioms Erdos1052Shell.of_unitaryPerfect
#print axioms Erdos1052Shell.log_euler_tail

#print axioms Erdos1052Shell.core625_at_1024
