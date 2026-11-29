import Mathlib

/-! A concrete factorial-aligned window for Erdős 396. Kummer certificates
avoid computing the central binomial coefficient itself. -/
namespace Window396

private theorem carries {n p e b : ℕ} (hp : p.Prime) (hb : Nat.log p (n+n) < b)
    (he : e ≤ ((Finset.Ico 1 b).filter (fun j => p^j ≤ n % p^j + n % p^j)).card) :
    p^e ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
  rwa [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]

theorem aligned_window_9 : Nat.factorial 9 ∣ 42123507753599+1 ∧
    Nat.descFactorial 42123507753599 9 ∣ Nat.centralBinom 42123507753599 := by
  constructor
  · decide +kernel
  · rw [show Nat.descFactorial 42123507753599 9 = 2^7 * (3^4 * (5^1 * (7^1 * (11^1 * (23^1 * (29^1 * (31^1 * (43^1 * (61^1 * (73^1 * (89^1 * (107^1 * (193^1 * (349^1 * (383^1 * (401^1 * (739^1 * (1367^1 * (2081^1 * (2887^1 * (9227^1 * (15083^1 * (16657^1 * (28051^1 * (30013^1 * (39791^1 * (100621^1 * (190901^1 * (587971^1 * (718171^1 * (1212011^1 * (1458371^1 * (2200711^1 * (2734409^1 * (6595619^1))))))))))))))))))))))))))))))))))) by decide +kernel]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 47) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 30) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 20) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 17) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 14) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 11) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 10) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 10) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 9) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 8) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 8) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 8) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 7) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 7) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 6) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 6) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 6) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 5) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 5) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 5) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 5) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 4) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel)
    · apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)
    apply carries (b := 3) (by norm_num1) (by decide +kernel) (by decide +kernel)

end Window396
