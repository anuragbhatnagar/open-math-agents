import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1
-- Credit: @anuragbhatnagar

namespace OMA.StepProof

lemma pow_mod_step (p : ℕ) (bits : List Bool) :
    ∀ e r : ℕ, (5 : ZMod p) ^ e = (r : ZMod p) →
      (5 : ZMod p) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
        ((bits.foldl (fun x b => if b then (x * x * 5) % p else (x * x) % p) r : ℕ) : ZMod p) := by
  induction bits with
  | nil =>
    intro e r h
    exact h
  | cons b bs ih =>
    intro e r h
    cases b
    · apply ih (2 * e) ((r * r) % p)
      rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod]
      push_cast
      ring
    · apply ih (2 * e + 1) ((r * r * 5) % p)
      rw [show 2 * e + 1 = e + e + 1 by omega, pow_add, pow_add, pow_one, h, ZMod.natCast_mod]
      push_cast
      ring

lemma witness_of_bits {p t k : ℕ} (bits : List Bool) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = t)
    (hr : bits.foldl (fun x b => if b then (x * x * 5) % p else (x * x) % p) 1 = p - 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + 5 ^ (t * (2 * k + 1)) ∧ q % 3 = 2 := by
  have hpow : (5 : ZMod p) ^ t = ((p - 1 : ℕ) : ZMod p) := by
    have h0 := pow_mod_step p bits 0 1 (by simp)
    rwa [he, hr] at h0
  have hz : ((5 ^ t + 1 : ℕ) : ZMod p) = 0 := by
    have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
    calc ((5 ^ t + 1 : ℕ) : ZMod p)
        = (5 : ZMod p) ^ t + 1 := by push_cast; rfl
      _ = ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by rw [hpow, Nat.cast_one]
      _ = (((p - 1) + 1 : ℕ) : ZMod p) := (Nat.cast_add (p - 1) 1).symm
      _ = (p : ZMod p) := by rw [hp1]
      _ = 0 := ZMod.natCast_self p
  have hdvd_base : p ∣ 5 ^ t + 1 := (ZMod.natCast_eq_zero_iff (5 ^ t + 1) p).mp hz
  have hdvd_odd : 5 ^ t + 1 ∣ 5 ^ (t * (2 * k + 1)) + 1 := by
    have h := (show Odd (2 * k + 1) from ⟨k, rfl⟩).nat_add_dvd_pow_add_pow (5 ^ t) 1
    rwa [one_pow, ← pow_mul] at h
  refine ⟨p, hp, hp2, ?_, hp3⟩
  rw [Nat.add_comm]
  exact hdvd_base.trans hdvd_odd

end OMA.StepProof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.StepProof.witness_of_bits (p := 40961)
      [true, false, true, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.StepProof.witness_of_bits (p := 114689)
      [true, true, true, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.StepProof.witness_of_bits (p := 59393)
      [true, true, true, false, true, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.StepProof.witness_of_bits (p := 40961)
      [true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.StepProof.witness_of_bits (p := 120833)
      [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.StepProof.witness_of_bits (p := 188417)
      [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false]
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
