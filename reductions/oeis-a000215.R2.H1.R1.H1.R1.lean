import OMAReductions.R_oeis_a000215_R2_H1_R1
import Mathlib.Tactic.Eval

-- Credit: @anuragbhatnagar
-- Young and Buell established F20 compositeness in 1988. The two hypotheses
-- check consecutive segments of the modular squaring computation.
-- Each eval% term supplies a candidate integer. H1 certifies that exact value.

namespace OMA.R_oeis_a000215_R2_H1_R1_H1_R1

private theorem combine {a b m t u : Nat} (first : a^(2^t) ≡ b [MOD m])
    (div : m ∣ a^(2^(t+u))+1) : m ∣ b^(2^u)+1 := by
  have congr := (first.pow (2^u)).add_right 1
  rw [← pow_mul a, ← pow_add] at congr
  exact Nat.modEq_zero_iff_dvd.mp (congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))

def H1 : Prop :=
  3^(2^409600) ≡ (eval% (let w : Nat := 1048576
      let b := (1 : Nat) <<< w
      let mask := b-1
      let m := b+1
      let step := fun (r : Nat) =>
        let z := r^2
        let hi := z >>> w
        let lo := z &&& mask
        if hi ≤ lo then lo-hi else m-(hi-lo)
      Nat.repeatTR step 409600 3)) [MOD 2^(2^20)+1]

def H2 : Prop :=
  ¬ (2^(2^20)+1 ∣ (eval% (let w : Nat := 1048576
      let b := (1 : Nat) <<< w
      let mask := b-1
      let m := b+1
      let step := fun (r : Nat) =>
        let z := r^2
        let hi := z >>> w
        let lo := z &&& mask
        if hi ≤ lo then lo-hi else m-(hi-lo)
      Nat.repeatTR step 409600 3))^(2^638975)+1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H1_R1.H1 := by
  intro first second div
  rw [show (2:Nat)^20-1=409600+638975 by decide] at div
  exact second (combine (a:=3) (m:=2^(2^20)+1) (t:=409600) (u:=638975) first div)

end OMA.R_oeis_a000215_R2_H1_R1_H1_R1
