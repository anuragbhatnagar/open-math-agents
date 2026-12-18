import FormalConjectures.Wikipedia.WolstenholmePrime

-- Problem: Wolstenholme Prime — wolstenholme bernoulli
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/WolstenholmePrime.lean:71 (declaration WolstenholmePrime.wolstenholme_bernoulli)
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Shortened proof: expand prod (1 + p/k) + prod (1 - p/k) in ZMod (p^4) to get
-- choose(2p-1, p-1) - 1 = -p^2 * sum k^-2; rewrite k^-2 = 2 k^(p-3) - k^(2p-4)
-- in ZMod (p^2) via Fermat; relate sum k^(2p-4) to sum k^(p-3) directly in ZMod (p^2)
-- by splitting 2k mod p (avoiding Kummer's congruence, power series, and qmod);
-- finish via Faulhaber's formula for m = p - 3 after clearing denominators.

open Finset
open scoped Nat

namespace OMA.Wolstenholme

private lemma isUnit_of_coprime {M a : ℕ} (ha : a.Coprime M) : IsUnit (a : ZMod M) :=
  ⟨ZMod.unitOfCoprime a ha, rfl⟩

private lemma mul_pow_eq_zero_iff {p a b : ℕ} (hp : 0 < p) (x : ZMod (p ^ (a + b))) :
    (p : ZMod (p ^ (a + b))) ^ a * x = 0 ↔
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) (ZMod (p ^ b)) x = 0 := by
  have : NeZero (p ^ (a + b)) := ⟨(pow_pos hp _).ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  generalize x.val = k
  rw [pow_add, Nat.mul_dvd_mul_iff_left (pow_pos hp a)]

private lemma mul_eq_zero_of_cast {p : ℕ} (hp : 0 < p) {x y : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = 0)
    (hy : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y = 0) : x * y = 0 := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  simpa only [← pow_two] using mul_dvd_mul hx hy

private lemma isUnit_of_cast_ne_zero {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x ≠ 0) : IsUnit x := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x]
  exact isUnit_of_coprime ((hp.coprime_iff_not_dvd.2 hx).symm.pow_right 2)

private lemma prod_add_prod_sub {ι R : Type*} [DecidableEq ι] [CommRing R] {h : R} (hh : h ^ 4 = 0)
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 + h * f i) + ∏ i ∈ s, (1 - h * f i) =
      2 + h ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2)) ∧
    h * (∏ i ∈ s, (1 + h * f i) - ∏ i ∈ s, (1 - h * f i)) = 2 * h ^ 2 * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [one_add_one_eq_two]
  | insert a s ha ih =>
    simp only [prod_insert ha, sum_insert ha]
    constructor
    · linear_combination ih.1 + f a * ih.2
    · linear_combination ih.2 + h ^ 2 * f a * ih.1 +
        f a * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) * hh

private lemma choose_mod_p4 {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) - 1 =
      -(p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 4)) ^ 2 := by
  let f : ℕ → ZMod (p ^ 4) := fun k => Ring.inverse (k : ZMod (p ^ 4))
  have hcop : ∀ k ∈ Ico 1 p, k.Coprime (p ^ 4) := fun k hk => by
    simp only [mem_Ico] at hk
    exact (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm.pow_right 4
  have hu : ∀ k ∈ Ico 1 p, IsUnit (k : ZMod (p ^ 4)) := fun k hk => isUnit_of_coprime (hcop k hk)
  have hinv : ∀ k ∈ Ico 1 p, (k : ZMod (p ^ 4)) * f k = 1 := fun k hk =>
    Ring.mul_inverse_cancel _ (hu k hk)
  have hP : IsUnit (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4))) := by
    rw [← Nat.cast_prod]; exact isUnit_of_coprime (Nat.Coprime.prod_left hcop)
  have hfac_id : ∀ n, ∏ k ∈ Ico 1 (n + 1), k = n ! := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  have hfac_shift : ∀ m, p ! * ∏ k ∈ Ico 1 (m + 1), (k + p) = (p + m)! := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_Ico_succ_top (by omega), ← mul_assoc, ih, show p + (m + 1) = (p + m) + 1 by omega,
        Nat.factorial_succ]; ring
  have hchoose_nat : (2 * p - 1).choose (p - 1) * (p - 1)! = ∏ k ∈ Ico 1 p, (k + p) := by
    apply Nat.mul_right_cancel (Nat.factorial_pos p)
    have h1 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
    rw [show 2 * p - 1 - (p - 1) = p by omega] at h1
    have h2 := hfac_shift (p - 1)
    rw [show p - 1 + 1 = p by omega, show p + (p - 1) = 2 * p - 1 by omega] at h2
    linarith
  have hprod_plus : ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 4)) * f k) =
      ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) := by
    apply hP.mul_left_cancel
    rw [← prod_mul_distrib]
    have h1 : ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4)) * (1 + (p : ZMod (p ^ 4)) * f k) =
        ∏ k ∈ Ico 1 p, ((k + p : ℕ) : ZMod (p ^ 4)) := by
      refine prod_congr rfl fun k hk => ?_
      push_cast; linear_combination (p : ZMod (p ^ 4)) * hinv k hk
    rw [h1, ← Nat.cast_prod, ← hchoose_nat, Nat.cast_mul, ← hfac_id (p - 1),
      show p - 1 + 1 = p by omega, Nat.cast_prod, mul_comm]
  have hprod_minus : ∏ k ∈ Ico 1 p, (1 - (p : ZMod (p ^ 4)) * f k) = 1 := by
    apply hP.mul_left_cancel
    rw [mul_one, ← prod_mul_distrib]
    have h1 : ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 4)) * (1 - (p : ZMod (p ^ 4)) * f k) =
        ∏ k ∈ Ico 1 p, ((-1 : ZMod (p ^ 4)) * ((p - k : ℕ) : ZMod (p ^ 4))) := by
      refine prod_congr rfl fun k hk => ?_
      rw [Nat.cast_sub (mem_Ico.1 hk).2.le]
      linear_combination -(p : ZMod (p ^ 4)) * hinv k hk
    rw [h1, prod_mul_distrib, prod_const, Nat.card_Ico]
    have heven : (-1 : ZMod (p ^ 4)) ^ (p - 1) = 1 :=
      (Nat.Prime.even_sub_one hp (by omega)).neg_one_pow
    rw [heven, one_mul]
    exact prod_nbij (fun k => p - k) (fun k hk => by simp only [mem_Ico] at hk ⊢; omega)
      (fun a ha b hb h => by simp only [mem_coe, mem_Ico] at ha hb; dsimp only at h; omega)
      (fun k hk => ⟨p - k, by simp only [mem_coe, mem_Ico] at hk ⊢; omega, by simp only [mem_coe, mem_Ico] at hk; dsimp only; omega⟩)
      (fun _ _ => rfl)
  have hp4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hS1 : (p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Ico 1 p, f k) ^ 2 = 0 := by
    have hrev : ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k :=
      sum_nbij (fun k => p - k) (fun k hk => by simp only [mem_Ico] at hk ⊢; omega)
        (fun a ha b hb h => by simp only [mem_coe, mem_Ico] at ha hb; dsimp only at h; omega)
        (fun k hk => ⟨p - k, by simp only [mem_coe, mem_Ico] at hk ⊢; omega, by simp only [mem_coe, mem_Ico] at hk; dsimp only; omega⟩)
        (fun _ _ => rfl)
    have h2S : 2 * ∑ k ∈ Ico 1 p, f k = (p : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 p, f k * f (p - k) := by
      calc 2 * ∑ k ∈ Ico 1 p, f k = ∑ k ∈ Ico 1 p, f k + ∑ k ∈ Ico 1 p, f (p - k) := by
            rw [two_mul, hrev]
        _ = ∑ k ∈ Ico 1 p, (f k + f (p - k)) := (sum_add_distrib).symm
        _ = (p : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 p, f k * f (p - k) := by
            rw [mul_sum]
            refine sum_congr rfl fun k hk => ?_
            have hpk : p - k ∈ Ico 1 p := by simp only [mem_Ico] at hk ⊢; omega
            have hsub : ((p - k : ℕ) : ZMod (p ^ 4)) + (k : ZMod (p ^ 4)) = p := by
              rw [Nat.cast_sub (mem_Ico.1 hk).2.le, sub_add_cancel]
            have hmul := (hu k hk).mul (hu (p - k) hpk)
            apply hmul.mul_left_cancel
            have hfk := hinv k hk
            have hfpk := hinv (p - k) hpk
            calc (k : ZMod (p ^ 4)) * ((p - k : ℕ) : ZMod (p ^ 4)) * (f k + f (p - k))
                = ((k : ZMod (p ^ 4)) * f k) * ((p - k : ℕ) : ZMod (p ^ 4)) +
                    (k : ZMod (p ^ 4)) * (((p - k : ℕ) : ZMod (p ^ 4)) * f (p - k)) := by ring
              _ = p := by rw [hfk, hfpk, one_mul, mul_one, hsub]
              _ = (p : ZMod (p ^ 4)) * ((k : ZMod (p ^ 4)) * f k) *
                    (((p - k : ℕ) : ZMod (p ^ 4)) * f (p - k)) := by rw [hfk, hfpk, mul_one, mul_one]
              _ = _ := by ring
    have h4 : (4 : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Ico 1 p, f k) ^ 2) = 0 := by
      linear_combination (p : ZMod (p ^ 4)) ^ 2 * (2 * ∑ k ∈ Ico 1 p, f k +
        (p : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 p, f k * f (p - k)) * h2S +
        (∑ k ∈ Ico 1 p, f k * f (p - k)) ^ 2 * hp4
    have hu4 : IsUnit (4 : ZMod (p ^ 4)) := by
      have : (4 : ℕ).Coprime (p ^ 4) := ((hp.coprime_iff_not_dvd.2 (by
        intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega))).symm).pow_right 4
      exact_mod_cast isUnit_of_coprime this
    exact hu4.mul_left_cancel (by simpa using h4)
  have hmain := (prod_add_prod_sub hp4 (Ico 1 p) f).1
  rw [hprod_plus, hprod_minus] at hmain
  linear_combination hmain + hS1

private lemma sum_inv_sq_eq {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
      2 * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3) -
        ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (2 * p - 4) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Ico] at hk
  have hcop : k.Coprime (p ^ 2) :=
    (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm.pow_right 2
  have hu : IsUnit ((k : ZMod (p ^ 2)) ^ 2) := (isUnit_of_coprime hcop).pow 2
  have hflt : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_natCast, map_one, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one (by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
  have hsq : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 = 0 := by
    rw [pow_two ((k : ZMod (p ^ 2)) ^ (p - 1) - 1)]
    exact mul_eq_zero_of_cast hp.pos hflt hflt
  apply hu.mul_left_cancel
  have hinv : (k : ZMod (p ^ 2)) * Ring.inverse (k : ZMod (p ^ 2)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_of_coprime hcop)
  have h1 : (k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (p - 3) = (k : ZMod (p ^ 2)) ^ (p - 1) := by
    rw [← pow_add, show 2 + (p - 3) = p - 1 by omega]
  have h2 : (k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ (2 * p - 4) =
      ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul, show 2 + (2 * p - 4) = (p - 1) * 2 by omega]
  linear_combination ((k : ZMod (p ^ 2)) * Ring.inverse (k : ZMod (p ^ 2)) + 1) * hinv -
    2 * h1 + h2 + hsq

private lemma sum_Ico_split_parity {R : Type*} [AddCommMonoid R] (h : ℕ) (g : ℕ → R) :
    ∑ k ∈ Ico 1 (2 * h + 1), g k =
      ∑ j ∈ range h, g (2 * j + 1) + ∑ j ∈ range h, g (2 * j + 2) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    abel

private lemma sum_pow_double {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : 1 ≤ m) :
    ((2 : ZMod (p ^ 2)) ^ m - 1) * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m =
      (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
        ∑ j ∈ range ((p - 1) / 2), ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by
    obtain ⟨t, ht⟩ := Nat.Prime.odd_of_ne_two hp (by omega); omega
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hadd_pow : ∀ (x : ZMod (p ^ 2)) (n : ℕ),
      (x + p) ^ (n + 1) = x ^ (n + 1) + (n + 1) * p * x ^ n := fun x n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (x + p), ih]
      push_cast
      linear_combination (n + 1 : ZMod (p ^ 2)) * x ^ n * hp2_zero
  have h2sum : (2 : ZMod (p ^ 2)) ^ m * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m =
      ∑ k ∈ Ico 1 p, ((2 * k : ℕ) : ZMod (p ^ 2)) ^ m := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => by push_cast; ring
  have hsplit : ∑ k ∈ Ico 1 p, ((2 * k : ℕ) : ZMod (p ^ 2)) ^ m =
      ∑ j ∈ range h, ((2 * j + 2 : ℕ) : ZMod (p ^ 2)) ^ m +
        ∑ j ∈ range h, (((2 * j + 1 : ℕ) : ZMod (p ^ 2)) + p) ^ m := by
    rw [← sum_Ico_consecutive _ (show 1 ≤ h + 1 by omega) (show h + 1 ≤ p by omega),
      sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show h + 1 - 1 = h by omega,
      show p - (h + 1) = h by omega]
    congr 1
    · refine sum_congr rfl fun j _ => by congr 2; omega
    · refine sum_congr rfl fun j _ => by rw [← Nat.cast_add]; congr 2; omega
  have hpar : ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m =
      ∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ m +
        ∑ j ∈ range h, ((2 * j + 2 : ℕ) : ZMod (p ^ 2)) ^ m := by
    rw [show Ico 1 p = Ico 1 (2 * h + 1) by rw [hp_eq]]
    exact sum_Ico_split_parity h (fun k => (k : ZMod (p ^ 2)) ^ m)
  have hexp : ∑ j ∈ range h, (((2 * j + 1 : ℕ) : ZMod (p ^ 2)) + p) ^ m =
      ∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ m +
        (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          ∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
    rw [mul_sum, ← sum_add_distrib]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine sum_congr rfl fun j _ => ?_
    simpa [Nat.cast_add, Nat.cast_one] using hadd_pow ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) m'
  rw [sub_mul, one_mul, h2sum, hsplit, hexp, hpar]
  ring

private lemma three_mul_sum_inv_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    3 * ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 =
      2 * ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3) := by
  have : Fact p.Prime := ⟨hp⟩
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set S1 := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3)
  set S2 := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (2 * p - 4)
  set h := (p - 1) / 2
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h2flt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h3ne : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hc1 : π ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) ≠ 0 := fun hz => by
    rw [map_sub, map_pow, map_ofNat, map_one, sub_eq_zero] at hz
    have h4 : (4 : ZMod p) * (2 : ZMod p) ^ (p - 3) = (2 : ZMod p) ^ (p - 1) := by
      rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (p - 3) = p - 1 by omega]
    rw [hz, mul_one, h2flt] at h4
    exact h3ne (by linear_combination h4)
  have hdiff0 : π ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - (2 : ZMod (p ^ 2)) ^ (p - 3)) = 0 := by
    simp only [π, map_sub, map_pow, map_ofNat]
    rw [show 2 * p - 4 = (p - 1) + (p - 3) by omega, pow_add, h2flt, one_mul, sub_self]
  have hc2 : π ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) ≠ 0 := by
    have : π ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) = π ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) := by
      simp only [map_sub, map_one] at hdiff0 ⊢; linear_combination hdiff0
    rwa [this]
  have heq1 := sum_pow_double hp (by omega) (show 1 ≤ p - 3 by omega)
  have heq2 := sum_pow_double hp (by omega) (show 1 ≤ 2 * p - 4 by omega)
  have hS2_zero : π S2 = 0 := by
    have h := congrArg π heq2
    simp only [map_mul, map_natCast, ZMod.natCast_self, mul_zero, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hc2
  have hswap : ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) * S2 =
      ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * S2 := by
    have := mul_eq_zero_of_cast hp.pos hdiff0 hS2_zero
    linear_combination this
  have hsum_eq : (p : ZMod (p ^ 2)) *
      ∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 4 - 1) =
      (p : ZMod (p ^ 2)) *
        ∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (p - 3 - 1) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    have hr : 0 < 2 * j + 1 ∧ 2 * j + 1 < p := by omega
    have hflt : π (((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (p - 1) - 1) = 0 := by
      simp only [π, map_sub, map_pow, map_natCast, map_one, sub_eq_zero]
      exact ZMod.pow_card_sub_one_eq_one (by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2)
    have hp0 : π (p : ZMod (p ^ 2)) = 0 := by simp [π]
    have h0 := mul_eq_zero_of_cast hp.pos hp0 hflt
    rw [show 2 * p - 4 - 1 = (p - 1) + (p - 3 - 1) by omega, pow_add]
    linear_combination ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (p - 3 - 1) * h0
  have hm1 : ((p - 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = -3 * (p : ZMod (p ^ 2)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hp2_zero
  have hm2 : ((2 * p - 4 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = -4 * (p : ZMod (p ^ 2)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linear_combination 2 * hp2_zero
  have hrel : ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (3 * S2) =
      ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (4 * S1) := by
    rw [mul_left_comm, ← hswap]
    linear_combination 3 * heq2 - 4 * heq1 +
      3 * (∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 4 - 1)) * hm2 -
      4 * (∑ j ∈ range h, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (p - 3 - 1)) * hm1 -
      12 * hsum_eq
  have h34 : 3 * S2 = 4 * S1 := (isUnit_of_cast_ne_zero hp hc1).mul_left_cancel hrel
  rw [sum_inv_sq_eq hp hp7]
  linear_combination -h34

private lemma bernoulli_den_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n ≤ p - 2, (bernoulli n).den.Coprime p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hrec := sum_range_pow 1 n
      rw [sum_range_one, Nat.cast_zero, zero_pow hn0, sum_range_succ, Nat.add_sub_cancel_left,
        Nat.choose_succ_self_right] at hrec
      have hn1_ne : (n + 1 : ℚ) ≠ 0 := by positivity
      have hB : bernoulli n =
          -(∑ i ∈ range n, bernoulli i * ((n + 1).choose i : ℚ)) * (1 / ((n + 1 : ℕ) : ℚ)) := by
        have hmul := congrArg (· * (n + 1 : ℚ)) hrec
        simp only [zero_mul, add_mul, sum_mul, div_mul_cancel₀ _ hn1_ne, pow_one] at hmul
        push_cast at hmul ⊢
        simp only [one_pow, mul_one] at hmul
        field_simp [hn1_ne]
        linear_combination -hmul
      have hsum_cop : (∑ i ∈ range n, bernoulli i * ((n + 1).choose i : ℚ)).den.Coprime p := by
        have : ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
            (∑ i ∈ s, bernoulli i * ((n + 1).choose i : ℚ)).den.Coprime p := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ihs =>
            intro hs
            rw [sum_insert ha]
            have ha_lt : a < n := hs a (mem_insert_self a s)
            have h1 : (bernoulli a * ((n + 1).choose a : ℚ)).den.Coprime p :=
              ((ih a ha_lt (by omega)).mul_left (by simp)).coprime_dvd_left
                (Rat.mul_den_dvd _ _)
            exact (h1.mul_left (ihs fun i hi => hs i (mem_insert_of_mem hi))).coprime_dvd_left
              (Rat.add_den_dvd _ _)
        exact this (range n) fun i hi => mem_range.1 hi
      have hinv_cop : (1 / ((n + 1 : ℕ) : ℚ)).den.Coprime p := by
        have hlt : n + 1 < p := by omega
        have hden : (1 / ((n + 1 : ℕ) : ℚ)).den = n + 1 := by
          rw [one_div, Rat.den_inv, if_neg (by positivity), Rat.num_natCast, Int.natAbs_natCast]
        rw [hden]
        exact (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
      rw [hB]
      have hneg_cop : (-(∑ i ∈ range n, bernoulli i * ((n + 1).choose i : ℚ))).den.Coprime p := by
        simpa using hsum_cop
      exact (hneg_cop.mul_left hinv_cop).coprime_dvd_left (Rat.mul_den_dvd _ _)

private lemma sum_pow_p_sub_three_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ (p - 3) = 0 ↔ (p : ℤ) ∣ (bernoulli' (p - 3)).num := by
  set m := p - 3
  have hm_pos : 0 < m := by omega
  have hden : ∀ i ∈ range (m + 1), (bernoulli i).den.Coprime p := fun i hi =>
    bernoulli_den_coprime hp i (by simp only [mem_range] at hi; omega)
  set D : ℕ := ∏ i ∈ range (m + 1), (bernoulli i).den
  have hD_cop : D.Coprime p := Nat.Coprime.prod_left hden
  have hterm_int : ∀ i ∈ range (m + 1),
      (D : ℚ) * bernoulli i = (((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num : ℤ) := by
    intro i hi
    have hdvd : (bernoulli i).den ∣ D := dvd_prod_of_mem _ hi
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (bernoulli i), mul_comm (bernoulli i),
      ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hfau := sum_range_pow p m
  have hfull : ∑ k ∈ range p, (k : ℚ) ^ m = ∑ k ∈ Ico 1 p, (k : ℚ) ^ m := by
    rw [sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow hm_pos.ne', zero_add]
  rw [hfull] at hfau
  have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
  have hQ : (D : ℚ) * (m + 1 : ℚ) * ∑ k ∈ Ico 1 p, (k : ℚ) ^ m =
      ∑ i ∈ range (m + 1), (((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num : ℤ) *
        ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) := by
    rw [hfau, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h1 : (D : ℚ) * (m + 1 : ℚ) * (bernoulli i * ((m + 1).choose i : ℚ) *
        (p : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)) =
        ((D : ℚ) * bernoulli i) * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) := by
      field_simp [hm1_ne]
    rw [h1, hterm_int i hi]
  have hZ : ((D : ℤ) * (m + 1 : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ m) =
      ∑ i ∈ range (m + 1), ((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num *
        ((m + 1).choose i : ℤ) * (p : ℤ) ^ (m + 1 - i) :=
    Int.cast_injective (α := ℚ) (by
      simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_pow,
        Int.cast_natCast] at hQ ⊢
      exact hQ)
  have hZM := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_pow,
    Int.cast_natCast] at hZM
  rw [sum_range_succ, show m = (m - 1) + 1 by omega, sum_range_succ] at hZM
  have hodd : bernoulli (m - 1) = 0 :=
    bernoulli_eq_zero_of_odd (by
      obtain ⟨t, ht⟩ := Nat.Prime.odd_of_ne_two hp (by omega)
      exact ⟨t - 2, by omega⟩) (by omega)
  have hrest : ∑ i ∈ range (m - 1),
      ((D / (bernoulli i).den : ℕ) : ZMod (p ^ 2)) * ((bernoulli i).num : ZMod (p ^ 2)) *
        ((m - 1 + 1 + 1).choose i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ (m - 1 + 1 + 1 - i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    have h2le : 2 ≤ m - 1 + 1 + 1 - i := by omega
    have hp0 : (p : ZMod (p ^ 2)) ^ (m - 1 + 1 + 1 - i) = 0 := by
      rw [← Nat.add_sub_of_le h2le, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [hp0, mul_zero]
  rw [hrest, zero_add, hodd, Rat.zero_num, Int.cast_zero, mul_zero, zero_mul, zero_mul, zero_add,
    show m - 1 + 1 + 1 - (m - 1 + 1) = 1 by omega, pow_one,
    show (m - 1 + 1 + 1).choose (m - 1 + 1) = m - 1 + 1 + 1 by exact Nat.choose_succ_self_right _] at hZM
  rw [show m - 1 + 1 = m by omega] at hZM
  have huD : IsUnit (D : ZMod (p ^ 2)) := isUnit_of_coprime (hD_cop.pow_right 2)
  have huM : IsUnit ((m + 1 : ℕ) : ZMod (p ^ 2)) := isUnit_of_coprime
    ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right 2)
  have huQ : IsUnit ((D / (bernoulli m).den : ℕ) : ZMod (p ^ 2)) := isUnit_of_coprime
    ((hD_cop.coprime_dvd_left (Nat.div_dvd_of_dvd (dvd_prod_of_mem _ (mem_range.2 (by omega))))).pow_right 2)
  have hEq : (D : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) *
      ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m =
      ((D / (bernoulli m).den : ℕ) : ZMod (p ^ 2)) * ((m + 1 : ℕ) : ZMod (p ^ 2)) *
        ((p : ZMod (p ^ 2)) * ((bernoulli m).num : ZMod (p ^ 2))) := by
    rw [Nat.cast_add, Nat.cast_one] at hZM ⊢; linear_combination hZM
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega : p - 3 ≠ 1)]
  have hiff1 : ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 2)) ^ m = 0 ↔
      (p : ZMod (p ^ 2)) * ((bernoulli m).num : ZMod (p ^ 2)) = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hEq
      exact (huQ.mul huM).mul_left_cancel (by simpa [mul_assoc] using hEq.symm)
    · intro h
      rw [h, mul_zero] at hEq
      exact (huD.mul huM).mul_left_cancel (by simpa [mul_assoc] using hEq)
  rw [hiff1, show (p : ZMod (p ^ 2)) * ((bernoulli m).num : ZMod (p ^ 2)) =
    (p : ZMod (p ^ (1 + 1))) ^ 1 * ((bernoulli m).num : ZMod (p ^ (1 + 1))) by simp,
    mul_pow_eq_zero_iff hp.pos, map_intCast, pow_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

end OMA.Wolstenholme

theorem OMA.solution : type_of% @WolstenholmePrime.wolstenholme_bernoulli := by
  intro p
  unfold WolstenholmePrime.IsWolstenholmePrime
  refine ⟨fun ⟨hp7, hp, h⟩ => ⟨hp7, hp, ?_⟩, fun ⟨hp7, hp, h⟩ => ⟨hp7, hp, ?_⟩⟩
  all_goals
    have hiff : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4] ↔
        (p : ℤ) ∣ (bernoulli' (p - 3)).num := by
      have h1 : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4] ↔
          ((2 * p - 1).choose (p - 1) : ZMod (p ^ 4)) - 1 = 0 := by
        rw [sub_eq_zero, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      rw [h1, OMA.Wolstenholme.choose_mod_p4 hp hp7, neg_mul, neg_eq_zero,
        show (4 : ℕ) = 2 + 2 by rfl, OMA.Wolstenholme.mul_pow_eq_zero_iff hp.pos]
      have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_add_left 2 2)) (ZMod (p ^ 2))
          (∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ (2 + 2))) ^ 2) =
          ∑ k ∈ Ico 1 p, Ring.inverse (k : ZMod (p ^ 2)) ^ 2 := by
        rw [map_sum]
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_Ico] at hk
        rw [map_pow]
        congr 1
        have hcop := (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm
        have hu2 := OMA.Wolstenholme.isUnit_of_coprime (hcop.pow_right 2)
        have hu4 := OMA.Wolstenholme.isUnit_of_coprime (hcop.pow_right 4)
        apply hu2.mul_left_cancel
        rw [Ring.mul_inverse_cancel _ hu2,
          ← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left 2 2)) (ZMod (p ^ 2))),
          ← map_mul, Ring.mul_inverse_cancel _ hu4, map_one]
      rw [hcast]
      have hu2 : IsUnit (2 : ZMod (p ^ 2)) := by
        exact_mod_cast OMA.Wolstenholme.isUnit_of_coprime
          ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (show 0 < 2 by omega) (show 2 < p by omega))).symm.pow_right 2)
      have hu3 : IsUnit (3 : ZMod (p ^ 2)) := by
        exact_mod_cast OMA.Wolstenholme.isUnit_of_coprime
          ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (show 0 < 3 by omega) (show 3 < p by omega))).symm.pow_right 2)
      rw [← OMA.Wolstenholme.sum_pow_p_sub_three_eq_zero_iff hp hp7]
      have h32 := OMA.Wolstenholme.three_mul_sum_inv_sq hp hp7
      exact ⟨fun h0 => hu2.mul_left_cancel (by rw [mul_zero, ← h32, h0, mul_zero]),
        fun h0 => hu3.mul_left_cancel (by rw [mul_zero, h32, h0, mul_zero])⟩
  · exact hiff.1 h
  · exact hiff.2 h
