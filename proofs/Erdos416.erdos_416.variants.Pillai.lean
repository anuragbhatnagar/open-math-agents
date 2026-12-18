import FormalConjectures.ErdosProblems.«416»
import Mathlib.NumberTheory.SumPrimeReciprocals

/-
Short proof of Pillai's theorem (V(x) = o(x)) via Turán's second moment method:
for any k, totient values n = φ(m) ≤ x either have 2^k ∣ n (when ω(m) > k) or
come from m ≤ 2^k x with ω(m) ≤ k, bounded by Chebyshev's inequality on the
number of prime divisors of m in a finite set P with ∑_{p ∈ P} 1/p large.
-/

open Filter Finset
open scoped BigOperators

theorem OMA.solution : type_of% @Erdos416.erdos_416.variants.Pillai := by
  change Erdos416.V =o[atTop] (id : ℝ → ℝ)
  classical
  have cardDvd (N d : ℕ) (hd : 0 < d) : ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
    have hbij : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
      ext m; simp only [mem_filter, mem_Icc, mem_image]
      exact ⟨fun ⟨⟨h1, h2⟩, k, hk⟩ => ⟨k, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩, hk.symm⟩,
        fun ⟨k, ⟨h1, h2⟩, hk⟩ => ⟨⟨by nlinarith, mul_comm d k ▸ (Nat.le_div_iff_mul_le hd).mp h2 |> (hk ▸ ·)⟩, k, hk.symm⟩⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc, Nat.add_sub_cancel]
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (2 / c)).exists
  let d : ℕ := 2 ^ k; have hd : 0 < d := by positivity
  let M : ℝ := max (2 * (k : ℝ)) (16 * (d : ℝ) / c) + 1
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, M < ∑ p ∈ s, if p.Prime then (p : ℝ)⁻¹ else 0 := by
    by_contra! h
    exact not_summable_one_div_on_primes <| summable_of_sum_le
      (fun p => by by_cases hp : p.Prime <;> simp [Set.indicator, hp])
      fun t => by simpa [Set.indicator, one_div] using h t
  let P := s.filter Nat.Prime; let S : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
  have hS : M < S := by simpa [S, P, sum_filter] using hs
  have hS0 : 0 < S := lt_trans (by positivity) hS
  let F (N : ℕ) := (Icc 1 N).filter fun m => m.primeFactors.card ≤ k
  have hTuran (N : ℕ) (hN : 2 * P.card ≤ N) : ((F N).card : ℝ) ≤ 8 / S * N := by
    let f (m : ℕ) : ℝ := ∑ p ∈ P, if p ∣ m then 1 else 0
    have h1 : (N : ℝ) * S - P.card ≤ ∑ m ∈ Icc 1 N, f m := by
      rw [sum_comm]; simp only [sum_boole]
      calc (N : ℝ) * S - P.card = ∑ p ∈ P, ((N : ℝ) * (p : ℝ)⁻¹ - 1) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
        _ ≤ _ := sum_le_sum fun p hp => by
            have hp0 := (mem_filter.mp hp).2.pos
            rw [cardDvd N p hp0, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hp0)]
            exact_mod_cast (show N ≤ (N / p + 1) * p by rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hp0).le)
    have h2 : ∑ m ∈ Icc 1 N, (f m) ^ 2 ≤ (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
      have hexp : ∑ m ∈ Icc 1 N, (f m) ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 N).filter fun m => p ∣ m ∧ q ∣ m).card : ℝ) := by
        simp_rw [f, sq, sum_mul, mul_sum, sum_comm (s := Icc 1 N)]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        rw [← sum_boole]; refine sum_congr rfl fun m _ => by by_cases hp : p ∣ m <;> by_cases hq : q ∣ m <;> simp [hp, hq]
      rw [hexp]
      calc _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) + (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
            sum_le_sum fun p hp => sum_le_sum fun q hq => by
              have hp' := (mem_filter.mp hp).2; have hq' := (mem_filter.mp hq).2
              by_cases h : p = q
              · subst h; simp only [↓reduceIte, and_self, cardDvd N p hp'.pos]
                have : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) * (p : ℝ)⁻¹ := by
                  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hp'.pos)]; exact_mod_cast Nat.div_mul_le_self N p
                linarith [show (0 : ℝ) ≤ (N : ℝ) * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ by positivity]
              · have heq : (Icc 1 N).filter (fun m => p ∣ m ∧ q ∣ m) = (Icc 1 N).filter (p * q ∣ ·) := by
                  ext m; simp only [mem_filter, and_congr_right_iff]; intro _
                  exact ⟨fun ⟨a, b⟩ => ((Nat.coprime_primes hp' hq').mpr h).mul_dvd_of_dvd_of_dvd a b,
                    fun e => ⟨(dvd_mul_right p q).trans e, (dvd_mul_left q p).trans e⟩⟩
                rw [heq, cardDvd N (p * q) (mul_pos hp'.pos hq'.pos), if_neg h, zero_add]
                have hpqR : (0 : ℝ) < (p : ℝ) * (q : ℝ) := by exact_mod_cast mul_pos hp'.pos hq'.pos
                have : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (q : ℝ)) :=
                  (le_div_iff₀ hpqR).mpr (by exact_mod_cast Nat.div_mul_le_self N (p * q))
                calc ((N / (p * q) : ℕ) : ℝ) ≤ _ := this
                  _ = (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by field_simp
        _ = (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
            simp_rw [sum_add_distrib, sum_ite_eq, ← mul_sum, ← sum_mul]
            rw [sum_congr rfl fun p hp => if_pos hp, ← mul_sum]; ring
    have hvar : ∑ m ∈ Icc 1 N, (f m - S) ^ 2 ≤ (N : ℝ) * S + 2 * S * P.card := by
      have hex : ∑ m ∈ Icc 1 N, (f m - S) ^ 2 = (∑ m ∈ Icc 1 N, (f m) ^ 2) - 2 * S * (∑ m ∈ Icc 1 N, f m) + (N : ℝ) * S ^ 2 := by
        simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [show ∑ m ∈ Icc 1 N, 2 * f m * S = 2 * S * ∑ m ∈ Icc 1 N, f m by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring]
      nlinarith
    have hmark : ((F N).card : ℝ) * (S / 2) ^ 2 ≤ ∑ m ∈ Icc 1 N, (f m - S) ^ 2 := calc
      _ = ∑ _m ∈ F N, (S / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ F N, (f m - S) ^ 2 := sum_le_sum fun m hm => by
          obtain ⟨hm1, hmk⟩ := mem_filter.mp hm
          have hfm : f m ≤ m.primeFactors.card := by
            simpa [f, sum_boole] using Nat.cast_le (α := ℝ).mpr <| card_le_card (s := P.filter (· ∣ m)) (t := m.primeFactors)
              fun p hp => Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2,
                by have := (mem_Icc.mp hm1).1; omega⟩
          have : (k : ℝ) ≤ S / 2 := by linarith [le_max_left (2 * (k : ℝ)) (16 * (d : ℝ) / c)]
          have : f m ≤ S / 2 := hfm.trans ((Nat.cast_le.mpr hmk).trans this)
          nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have : (2 * P.card : ℝ) ≤ N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, le_div_iff₀ hS0]; nlinarith
  have hcount (x : ℕ) : ((Icc 1 x).filter fun n => ∃ m : ℕ, m.totient = n).card ≤ x / d + (F (d * x)).card := by
    have h2pow {m : ℕ} (hm : k < m.primeFactors.card) : d ∣ m.totient := by
      let O := m.primeFactors.erase 2
      have hkO : k ≤ O.card := by
        by_cases h2 : 2 ∈ m.primeFactors
        · rw [show O.card = m.primeFactors.card - 1 from card_erase_of_mem h2]; omega
        · simpa [O, erase_eq_of_notMem h2] using hm.le
      refine (Nat.pow_dvd_pow 2 hkO).trans ((?_ : 2 ^ O.card ∣ ∏ p ∈ O, (p - 1)).trans ?_)
      · rw [← prod_const]; exact prod_dvd_prod_of_dvd _ _ fun p hp =>
          ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).even_sub_one (mem_erase.mp hp).1).two_dvd
      · rw [Nat.totient_eq_div_primeFactors_mul]
        exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.dvd_mul_left _ _)
    have hle {m : ℕ} (hm : m.primeFactors.card ≤ k) : m ≤ d * m.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      have hpr : ∏ p ∈ m.primeFactors, p ≤ d * ∏ p ∈ m.primeFactors, (p - 1) := calc
        _ ≤ ∏ p ∈ m.primeFactors, (2 * (p - 1)) := prod_le_prod' fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
        _ = 2 ^ m.primeFactors.card * ∏ p ∈ m.primeFactors, (p - 1) := by rw [prod_mul_distrib, prod_const]
        _ ≤ d * ∏ p ∈ m.primeFactors, (p - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)
      calc m = m / (∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, p := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)).symm
        _ ≤ m / (∏ p ∈ m.primeFactors, p) * (d * ∏ p ∈ m.primeFactors, (p - 1)) := Nat.mul_le_mul_left _ hpr
        _ = d * (m / (∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, (p - 1)) := by ring
    refine (card_le_card (t := (Icc 1 x).filter (d ∣ ·) ∪ (F (d * x)).image Nat.totient) fun v hv => ?_).trans
      ((card_union_le _ _).trans (by rw [cardDvd x d hd]; exact Nat.add_le_add_left card_image_le _))
    obtain ⟨hvI, m, rfl⟩ := mem_filter.mp hv
    by_cases hm : k < m.primeFactors.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hvI, h2pow hm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hvI).1.trans (Nat.totient_le m),
        (hle (not_lt.mp hm)).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hvI).2)⟩, not_lt.mp hm⟩, rfl⟩)
  filter_upwards [eventually_ge_atTop (max 0 (2 * (P.card : ℝ)))] with x hx
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
  have hN : 2 * P.card ≤ d * ⌊x⌋₊ := (Nat.le_floor (by exact_mod_cast le_trans (le_max_right _ _) hx)).trans (Nat.le_mul_of_pos_left _ hd)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Erdos416.V x), id_eq, Real.norm_of_nonneg hx0]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (1 : ℝ) / d ≤ c / 2 := (div_le_iff₀ hdR).mpr (by have := (div_le_iff₀ hc).mp hk; push_cast [d]; linarith)
  have h8 : 8 / S * (d : ℝ) ≤ c / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS0]
    have hSc : 16 * (d : ℝ) / c ≤ S := le_trans (by dsimp [M]; linarith [le_max_right (2 * (k : ℝ)) (16 * (d : ℝ) / c)]) hS.le
    have := (div_le_iff₀ hc).mp hSc; linarith
  calc Erdos416.V x ≤ ((⌊x⌋₊ / d : ℕ) : ℝ) + ((F (d * ⌊x⌋₊)).card : ℝ) := by exact_mod_cast hcount ⌊x⌋₊
    _ ≤ (⌊x⌋₊ : ℝ) / d + 8 / S * ((d * ⌊x⌋₊ : ℕ) : ℝ) := add_le_add ((le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d)) (hTuran _ hN)
    _ = ((1 : ℝ) / d + 8 / S * (d : ℝ)) * ⌊x⌋₊ := by push_cast; ring
    _ ≤ (c / 2 + c / 2) * ⌊x⌋₊ := mul_le_mul_of_nonneg_right (add_le_add hdc h8) (by positivity)
    _ = c * ⌊x⌋₊ := by ring
    _ ≤ c * x := mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hc.le
