import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-! On a factorial-aligned window, each individual divisibility test supplies
the full weight at that index once the common multiple also covers n+1. -/

/-- If a weighted divisor divides both x+a and m, the missing weight can be
restored to x in m: after cancellation it is coprime to x/a. -/
private theorem liftWeight {a w x m : ℕ} (ha : 0 < a)
    (hs : a*w ∣ x+a) (hm : a*w ∣ m) (hx : x ∣ m) : x*w ∣ m := by
  have haS := (dvd_mul_right a w).trans hs
  have hax : a ∣ x := (Nat.dvd_add_iff_left (dvd_refl a)).mpr haS
  obtain ⟨u, rfl⟩ := hax
  obtain ⟨b, rfl⟩ := hm
  rw [← Nat.mul_add_one] at hs
  have hwu : w ∣ u+1 := Nat.dvd_of_mul_dvd_mul_left ha hs
  have hc : u.Coprime w := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)).of_dvd_right hwu
  rw [Nat.mul_assoc] at hx
  have hu : u ∣ w*b := Nat.dvd_of_mul_dvd_mul_left ha hx
  have hub : u ∣ b := hc.dvd_of_dvd_mul_left hu
  obtain ⟨t, rfl⟩ := hub
  exact ⟨t, by ring⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro k n m hn ha hC terms i hi
  have hfac : (i+1).factorial * (k-i).factorial ∣ (k+1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : i+1 ≤ k+1)
    rw [show k+1-(i+1) = k-i by omega] at h
    exact ⟨(k+1).choose (i+1), by rw [← h]; ring⟩
  rw [Nat.factorial_succ, Nat.mul_assoc] at hfac
  rw [Nat.mul_assoc]
  apply liftWeight (a := i+1) (Nat.succ_pos i) _ ((hfac.trans ha).trans hC) (terms i hi)
  simpa only [show n-i+(i+1) = n+1 by omega] using hfac.trans ha
