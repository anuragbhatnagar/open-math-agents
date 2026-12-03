import OMAReductions.R_oeis_a000215_R2_H1_R1_H1_R1
import Mathlib.Tactic.Eval

-- Credit: @anuragbhatnagar
-- Checkpoints are candidate numbers. Each block equality is verified independently
-- in the Lean kernel. The calculation follows Young and Buell (1988).


namespace FermatFold

def modulus (w : Nat) : Nat := (1 <<< w) + 1

def square (w r : Nat) : Nat :=
  let z := r^2
  let hi := z >>> w
  let lo := z &&& ((1 <<< w)-1)
  if hi ≤ lo then lo-hi else modulus w-(hi-lo)

def iterate (w seed : Nat) : Nat → Nat
  | 0 => seed
  | n+1 => square w (iterate w seed n)

end FermatFold

namespace FermatFold

theorem square_eq_mod {w r : ℕ} (hr : r < modulus w) :
    square w r = (r*r) % modulus w := by
  simp only [square, pow_two, modulus, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod] at hr ⊢
  let b : ℕ := 2^w
  let hi := r*r/b
  let lo := r*r%b
  have bp : 0<b := Nat.two_pow_pos _
  have rl : r ≤ b := by omega
  have loLt : lo < b := Nat.mod_lt _ bp
  have hiLe : hi ≤ b := by
    dsimp [hi]
    exact (Nat.div_le_div_right (Nat.mul_le_mul rl rl)).trans (by simp [bp.ne'])
  have split : lo + b*hi = r*r := Nat.mod_add_div _ _
  change (if hi ≤ lo then lo-hi else b+1-(hi-lo)) = r*r%(b+1)
  have base : (b+1)*hi=b*hi+hi := by ring
  by_cases h : hi ≤ lo
  · rw [if_pos h, show r*r = (lo-hi)+(b+1)*hi by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Nat.sub_le lo hi).trans loLt.le))]
  · have dec : 1 ≤ hi := by omega
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : hi ≠ 0)
    have nxt : (b+1)*hi=(b+1)*v+(b+1) := by rw [hv,Nat.mul_succ]
    rw [if_neg h, show r*r = (b+1-(hi-lo))+(b+1)*v by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.succ_pos b) (Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)))]

theorem iterate_add (w seed a b : ℕ) :
    iterate w seed (a+b) = iterate w (iterate w seed a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (square w) ih

theorem iterate_spec {w seed : ℕ} (small : seed < modulus w) (n : ℕ) :
    iterate w seed n = seed^(2^n) % modulus w := by
  have pos : 0 < modulus w := by simp [modulus]
  induction n with
  | zero => simp [iterate,Nat.mod_eq_of_lt small]
  | succ n ih =>
    rw [iterate,square_eq_mod (by rw [ih]; exact Nat.mod_lt _ pos),ih,Nat.mod_mul_mod,
      Nat.mul_mod_mod, pow_succ, pow_mul, pow_two]



private theorem congr_of_run {w seed n c : Nat} (small : seed < modulus w)
    (run : iterate w seed n = c) : seed^(2^n) ≡ c [MOD modulus w] := by
  rw [iterate_spec small] at run
  rw [← run]
  exact (Nat.mod_modEq _ _).symm

private theorem fails_of_run {w seed n c : Nat} (small : seed < modulus w)
    (run : iterate w seed n = c) (bad : ¬ modulus w ∣ c+1) :
    ¬ modulus w ∣ seed^(2^n)+1 := by
  intro div
  exact bad (Nat.modEq_zero_iff_dvd.mp (((congr_of_run small run).add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr div)))

private def candidate : Nat → Nat → Nat
  | 0,r => r
  | k+1,r => candidate k (square 1048576 r)


-- Read the certified interval boundary directly from the first hypothesis.
private def intervalBoundary {a b m : Nat}
    (_ : Nat.ModEq m a b = OMA.R_oeis_a000215_R2_H1_R1_H1_R1.H1) : Nat := b

private def c0 : Nat := intervalBoundary (Eq.refl OMA.R_oeis_a000215_R2_H1_R1_H1_R1.H1)
private def c2048 : Nat := eval% candidate 2048 c0
private def c4096 : Nat := eval% candidate 2048 c2048
private def c6144 : Nat := eval% candidate 2048 c4096
private def c8192 : Nat := eval% candidate 2048 c6144
private def c10240 : Nat := eval% candidate 2048 c8192
private def c12288 : Nat := eval% candidate 2048 c10240
private def c14336 : Nat := eval% candidate 2048 c12288
private def c16384 : Nat := eval% candidate 2048 c14336
private def c18432 : Nat := eval% candidate 2048 c16384
private def c20480 : Nat := eval% candidate 2048 c18432
private def c22528 : Nat := eval% candidate 2048 c20480
private def c24576 : Nat := eval% candidate 2048 c22528
private def c26624 : Nat := eval% candidate 2048 c24576
private def c28672 : Nat := eval% candidate 2048 c26624
private def c30720 : Nat := eval% candidate 2048 c28672
private def c32768 : Nat := eval% candidate 2048 c30720
private def c34816 : Nat := eval% candidate 2048 c32768
private def c36864 : Nat := eval% candidate 2048 c34816
private def c38912 : Nat := eval% candidate 2048 c36864
private def c40960 : Nat := eval% candidate 2048 c38912
private def c43008 : Nat := eval% candidate 2048 c40960
private def c45056 : Nat := eval% candidate 2048 c43008
private def c47104 : Nat := eval% candidate 2048 c45056
private def c49152 : Nat := eval% candidate 2048 c47104
private def c51200 : Nat := eval% candidate 2048 c49152
private def c53248 : Nat := eval% candidate 2048 c51200
private def c55296 : Nat := eval% candidate 2048 c53248
private def c57344 : Nat := eval% candidate 2048 c55296
private def c59392 : Nat := eval% candidate 2048 c57344
private def c61440 : Nat := eval% candidate 2048 c59392
private def c63488 : Nat := eval% candidate 2048 c61440
private def c65536 : Nat := eval% candidate 2048 c63488
private def c67584 : Nat := eval% candidate 2048 c65536
private def c69632 : Nat := eval% candidate 2048 c67584
private def c71680 : Nat := eval% candidate 2048 c69632
private def c73728 : Nat := eval% candidate 2048 c71680
private def c75776 : Nat := eval% candidate 2048 c73728
private def c77824 : Nat := eval% candidate 2048 c75776
private def c79872 : Nat := eval% candidate 2048 c77824
private def c81920 : Nat := eval% candidate 2048 c79872
private def c83968 : Nat := eval% candidate 2048 c81920
private def c86016 : Nat := eval% candidate 2048 c83968
private def c88064 : Nat := eval% candidate 2048 c86016
private def c90112 : Nat := eval% candidate 2048 c88064
private def c92160 : Nat := eval% candidate 2048 c90112
private def c94208 : Nat := eval% candidate 2048 c92160
private def c96256 : Nat := eval% candidate 2048 c94208
private def c98304 : Nat := eval% candidate 2048 c96256
private def c100352 : Nat := eval% candidate 2048 c98304
private def c102400 : Nat := eval% candidate 2048 c100352
private def c104448 : Nat := eval% candidate 2048 c102400
private def c106496 : Nat := eval% candidate 2048 c104448
private def c108544 : Nat := eval% candidate 2048 c106496
private def c110592 : Nat := eval% candidate 2048 c108544
private def c112640 : Nat := eval% candidate 2048 c110592
private def c114688 : Nat := eval% candidate 2048 c112640
private def c116736 : Nat := eval% candidate 2048 c114688
private def c118784 : Nat := eval% candidate 2048 c116736
private def c120832 : Nat := eval% candidate 2048 c118784
private def c122880 : Nat := eval% candidate 2048 c120832
private def c124928 : Nat := eval% candidate 2048 c122880
private def c126976 : Nat := eval% candidate 2048 c124928
private def c129024 : Nat := eval% candidate 2048 c126976
private def c131072 : Nat := eval% candidate 2048 c129024
private def c133120 : Nat := eval% candidate 2048 c131072
private def c135168 : Nat := eval% candidate 2048 c133120
private def c137216 : Nat := eval% candidate 2048 c135168
private def c139264 : Nat := eval% candidate 2048 c137216
private def c141312 : Nat := eval% candidate 2048 c139264
private def c143360 : Nat := eval% candidate 2048 c141312
private def c145408 : Nat := eval% candidate 2048 c143360
private def c147456 : Nat := eval% candidate 2048 c145408
private def c149504 : Nat := eval% candidate 2048 c147456
private def c151552 : Nat := eval% candidate 2048 c149504
private def c153600 : Nat := eval% candidate 2048 c151552
private def c155648 : Nat := eval% candidate 2048 c153600
private def c157696 : Nat := eval% candidate 2048 c155648
private def c159744 : Nat := eval% candidate 2048 c157696
private def c161792 : Nat := eval% candidate 2048 c159744
private def c163840 : Nat := eval% candidate 2048 c161792
private def c165888 : Nat := eval% candidate 2048 c163840
private def c167936 : Nat := eval% candidate 2048 c165888
private def c169984 : Nat := eval% candidate 2048 c167936
private def c172032 : Nat := eval% candidate 2048 c169984
private def c174080 : Nat := eval% candidate 2048 c172032
private def c176128 : Nat := eval% candidate 2048 c174080
private def c178176 : Nat := eval% candidate 2048 c176128
private def c180224 : Nat := eval% candidate 2048 c178176
private def c182272 : Nat := eval% candidate 2048 c180224
private def c184320 : Nat := eval% candidate 2048 c182272
private def c186368 : Nat := eval% candidate 2048 c184320
private def c188416 : Nat := eval% candidate 2048 c186368
private def c190464 : Nat := eval% candidate 2048 c188416
private def c192512 : Nat := eval% candidate 2048 c190464
private def c194560 : Nat := eval% candidate 2048 c192512
private def c196608 : Nat := eval% candidate 2048 c194560
private def c198656 : Nat := eval% candidate 2048 c196608
private def c200704 : Nat := eval% candidate 2048 c198656
private def c202752 : Nat := eval% candidate 2048 c200704
private def c204800 : Nat := eval% candidate 2048 c202752
private def c206848 : Nat := eval% candidate 2048 c204800
private def c208896 : Nat := eval% candidate 2048 c206848
private def c210944 : Nat := eval% candidate 2048 c208896
private def c212992 : Nat := eval% candidate 2048 c210944
private def c215040 : Nat := eval% candidate 2048 c212992
private def c217088 : Nat := eval% candidate 2048 c215040
private def c219136 : Nat := eval% candidate 2048 c217088
private def c221184 : Nat := eval% candidate 2048 c219136
private def c223232 : Nat := eval% candidate 2048 c221184
private def c225280 : Nat := eval% candidate 2048 c223232
private def c227328 : Nat := eval% candidate 2048 c225280
private def c229376 : Nat := eval% candidate 2048 c227328
private def c231424 : Nat := eval% candidate 2048 c229376
private def c233472 : Nat := eval% candidate 2048 c231424
private def c235520 : Nat := eval% candidate 2048 c233472
private def c237568 : Nat := eval% candidate 2048 c235520
private def c239616 : Nat := eval% candidate 2048 c237568
private def c241664 : Nat := eval% candidate 2048 c239616
private def c243712 : Nat := eval% candidate 2048 c241664
private def c245760 : Nat := eval% candidate 2048 c243712
private def c247808 : Nat := eval% candidate 2048 c245760
private def c249856 : Nat := eval% candidate 2048 c247808
private def c251904 : Nat := eval% candidate 2048 c249856
private def c253952 : Nat := eval% candidate 2048 c251904
private def c256000 : Nat := eval% candidate 2048 c253952
private def c258048 : Nat := eval% candidate 2048 c256000
private def c260096 : Nat := eval% candidate 2048 c258048
private def c262144 : Nat := eval% candidate 2048 c260096
private def c264192 : Nat := eval% candidate 2048 c262144
private def c266240 : Nat := eval% candidate 2048 c264192
private def c268288 : Nat := eval% candidate 2048 c266240
private def c270336 : Nat := eval% candidate 2048 c268288
private def c272384 : Nat := eval% candidate 2048 c270336
private def c274432 : Nat := eval% candidate 2048 c272384
private def c276480 : Nat := eval% candidate 2048 c274432
private def c278528 : Nat := eval% candidate 2048 c276480
private def c280576 : Nat := eval% candidate 2048 c278528
private def c282624 : Nat := eval% candidate 2048 c280576
private def c284672 : Nat := eval% candidate 2048 c282624
private def c286720 : Nat := eval% candidate 2048 c284672
private def c288768 : Nat := eval% candidate 2048 c286720
private def c290816 : Nat := eval% candidate 2048 c288768
private def c292864 : Nat := eval% candidate 2048 c290816
private def c294912 : Nat := eval% candidate 2048 c292864
private def c296960 : Nat := eval% candidate 2048 c294912
private def c299008 : Nat := eval% candidate 2048 c296960
private def c301056 : Nat := eval% candidate 2048 c299008
private def c303104 : Nat := eval% candidate 2048 c301056
private def c305152 : Nat := eval% candidate 2048 c303104
private def c307200 : Nat := eval% candidate 2048 c305152
private def c309248 : Nat := eval% candidate 2048 c307200
private def c311296 : Nat := eval% candidate 2048 c309248
private def c313344 : Nat := eval% candidate 2048 c311296
private def c315392 : Nat := eval% candidate 2048 c313344
private def c317440 : Nat := eval% candidate 2048 c315392
private def c319488 : Nat := eval% candidate 2048 c317440
private def c321536 : Nat := eval% candidate 2048 c319488
private def c323584 : Nat := eval% candidate 2048 c321536
private def c325632 : Nat := eval% candidate 2048 c323584
private def c327680 : Nat := eval% candidate 2048 c325632
private def c329728 : Nat := eval% candidate 2048 c327680
private def c331776 : Nat := eval% candidate 2048 c329728
private def c333824 : Nat := eval% candidate 2048 c331776
private def c335872 : Nat := eval% candidate 2048 c333824
private def c337920 : Nat := eval% candidate 2048 c335872
private def c339968 : Nat := eval% candidate 2048 c337920
private def c342016 : Nat := eval% candidate 2048 c339968
private def c344064 : Nat := eval% candidate 2048 c342016
private def c346112 : Nat := eval% candidate 2048 c344064
private def c348160 : Nat := eval% candidate 2048 c346112
private def c350208 : Nat := eval% candidate 2048 c348160
private def c352256 : Nat := eval% candidate 2048 c350208
private def c354304 : Nat := eval% candidate 2048 c352256
private def c356352 : Nat := eval% candidate 2048 c354304
private def c358400 : Nat := eval% candidate 2048 c356352
private def c360448 : Nat := eval% candidate 2048 c358400
private def c362496 : Nat := eval% candidate 2048 c360448
private def c364544 : Nat := eval% candidate 2048 c362496
private def c366592 : Nat := eval% candidate 2048 c364544
private def c368640 : Nat := eval% candidate 2048 c366592
private def c370688 : Nat := eval% candidate 2048 c368640
private def c372736 : Nat := eval% candidate 2048 c370688
private def c374784 : Nat := eval% candidate 2048 c372736
private def c376832 : Nat := eval% candidate 2048 c374784
private def c378880 : Nat := eval% candidate 2048 c376832
private def c380928 : Nat := eval% candidate 2048 c378880
private def c382976 : Nat := eval% candidate 2048 c380928
private def c385024 : Nat := eval% candidate 2048 c382976
private def c387072 : Nat := eval% candidate 2048 c385024
private def c389120 : Nat := eval% candidate 2048 c387072
private def c391168 : Nat := eval% candidate 2048 c389120
private def c393216 : Nat := eval% candidate 2048 c391168
private def c395264 : Nat := eval% candidate 2048 c393216
private def c397312 : Nat := eval% candidate 2048 c395264
private def c399360 : Nat := eval% candidate 2048 c397312
private def c401408 : Nat := eval% candidate 2048 c399360
private def c403456 : Nat := eval% candidate 2048 c401408
private def c405504 : Nat := eval% candidate 2048 c403456
private def c407552 : Nat := eval% candidate 2048 c405504
private def c409600 : Nat := eval% candidate 2048 c407552
private def c411648 : Nat := eval% candidate 2048 c409600
private def c413696 : Nat := eval% candidate 2048 c411648
private def c415744 : Nat := eval% candidate 2048 c413696
private def c417792 : Nat := eval% candidate 2048 c415744
private def c419840 : Nat := eval% candidate 2048 c417792
private def c421888 : Nat := eval% candidate 2048 c419840
private def c423936 : Nat := eval% candidate 2048 c421888
private def c425984 : Nat := eval% candidate 2048 c423936
private def c428032 : Nat := eval% candidate 2048 c425984
private def c430080 : Nat := eval% candidate 2048 c428032
private def c432128 : Nat := eval% candidate 2048 c430080
private def c434176 : Nat := eval% candidate 2048 c432128
private def c436224 : Nat := eval% candidate 2048 c434176
private def c438272 : Nat := eval% candidate 2048 c436224
private def c440320 : Nat := eval% candidate 2048 c438272
private def c442368 : Nat := eval% candidate 2048 c440320
private def c444416 : Nat := eval% candidate 2048 c442368
private def c446464 : Nat := eval% candidate 2048 c444416
private def c448512 : Nat := eval% candidate 2048 c446464
private def c450560 : Nat := eval% candidate 2048 c448512
private def c452608 : Nat := eval% candidate 2048 c450560
private def c454656 : Nat := eval% candidate 2048 c452608
private def c456704 : Nat := eval% candidate 2048 c454656
private def c458752 : Nat := eval% candidate 2048 c456704
private def c460800 : Nat := eval% candidate 2048 c458752
private def c462848 : Nat := eval% candidate 2048 c460800
private def c464896 : Nat := eval% candidate 2048 c462848
private def c466944 : Nat := eval% candidate 2048 c464896
private def c468992 : Nat := eval% candidate 2048 c466944
private def c471040 : Nat := eval% candidate 2048 c468992
private def c473088 : Nat := eval% candidate 2048 c471040
private def c475136 : Nat := eval% candidate 2048 c473088
private def c477184 : Nat := eval% candidate 2048 c475136
private def c479232 : Nat := eval% candidate 2048 c477184
private def c481280 : Nat := eval% candidate 2048 c479232
private def c483328 : Nat := eval% candidate 2048 c481280
private def c485376 : Nat := eval% candidate 2048 c483328
private def c487424 : Nat := eval% candidate 2048 c485376
private def c489472 : Nat := eval% candidate 2048 c487424
private def c491520 : Nat := eval% candidate 2048 c489472
private def c493568 : Nat := eval% candidate 2048 c491520
private def c495616 : Nat := eval% candidate 2048 c493568
private def c497664 : Nat := eval% candidate 2048 c495616
private def c499712 : Nat := eval% candidate 2048 c497664
private def c501760 : Nat := eval% candidate 2048 c499712
private def c503808 : Nat := eval% candidate 2048 c501760
private def c505856 : Nat := eval% candidate 2048 c503808
private def c507904 : Nat := eval% candidate 2048 c505856
private def c509952 : Nat := eval% candidate 2048 c507904
private def c512000 : Nat := eval% candidate 2048 c509952
private def c514048 : Nat := eval% candidate 2048 c512000
private def c516096 : Nat := eval% candidate 2048 c514048
private def c518144 : Nat := eval% candidate 2048 c516096
private def c520192 : Nat := eval% candidate 2048 c518144
private def c522240 : Nat := eval% candidate 2048 c520192
private def c524288 : Nat := eval% candidate 2048 c522240
private def c526336 : Nat := eval% candidate 2048 c524288
private def c528384 : Nat := eval% candidate 2048 c526336
private def c530432 : Nat := eval% candidate 2048 c528384
private def c532480 : Nat := eval% candidate 2048 c530432
private def c534528 : Nat := eval% candidate 2048 c532480
private def c536576 : Nat := eval% candidate 2048 c534528
private def c538624 : Nat := eval% candidate 2048 c536576
private def c540672 : Nat := eval% candidate 2048 c538624
private def c542720 : Nat := eval% candidate 2048 c540672
private def c544768 : Nat := eval% candidate 2048 c542720
private def c546816 : Nat := eval% candidate 2048 c544768
private def c548864 : Nat := eval% candidate 2048 c546816
private def c550912 : Nat := eval% candidate 2048 c548864
private def c552960 : Nat := eval% candidate 2048 c550912
private def c555008 : Nat := eval% candidate 2048 c552960
private def c557056 : Nat := eval% candidate 2048 c555008
private def c559104 : Nat := eval% candidate 2048 c557056
private def c561152 : Nat := eval% candidate 2048 c559104
private def c563200 : Nat := eval% candidate 2048 c561152
private def c565248 : Nat := eval% candidate 2048 c563200
private def c567296 : Nat := eval% candidate 2048 c565248
private def c569344 : Nat := eval% candidate 2048 c567296
private def c571392 : Nat := eval% candidate 2048 c569344
private def c573440 : Nat := eval% candidate 2048 c571392
private def c575488 : Nat := eval% candidate 2048 c573440
private def c577536 : Nat := eval% candidate 2048 c575488
private def c579584 : Nat := eval% candidate 2048 c577536
private def c581632 : Nat := eval% candidate 2048 c579584
private def c583680 : Nat := eval% candidate 2048 c581632
private def c585728 : Nat := eval% candidate 2048 c583680
private def c587776 : Nat := eval% candidate 2048 c585728
private def c589824 : Nat := eval% candidate 2048 c587776
private def c591872 : Nat := eval% candidate 2048 c589824
private def c593920 : Nat := eval% candidate 2048 c591872
private def c595968 : Nat := eval% candidate 2048 c593920
private def c598016 : Nat := eval% candidate 2048 c595968
private def c600064 : Nat := eval% candidate 2048 c598016
private def c602112 : Nat := eval% candidate 2048 c600064
private def c604160 : Nat := eval% candidate 2048 c602112
private def c606208 : Nat := eval% candidate 2048 c604160
private def c608256 : Nat := eval% candidate 2048 c606208
private def c610304 : Nat := eval% candidate 2048 c608256
private def c612352 : Nat := eval% candidate 2048 c610304
private def c614400 : Nat := eval% candidate 2048 c612352
private def c616448 : Nat := eval% candidate 2048 c614400
private def c618496 : Nat := eval% candidate 2048 c616448
private def c620544 : Nat := eval% candidate 2048 c618496
private def c622592 : Nat := eval% candidate 2048 c620544
private def c624640 : Nat := eval% candidate 2048 c622592
private def c626688 : Nat := eval% candidate 2048 c624640
private def c628736 : Nat := eval% candidate 2048 c626688
private def c630784 : Nat := eval% candidate 2048 c628736
private def c632832 : Nat := eval% candidate 2048 c630784
private def c634880 : Nat := eval% candidate 2048 c632832
private def c636928 : Nat := eval% candidate 2048 c634880
private def c638975 : Nat := eval% candidate 2047 c636928
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b2048 : iterate 1048576 c0 2048 = c2048 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b4096 : iterate 1048576 c2048 2048 = c4096 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b6144 : iterate 1048576 c4096 2048 = c6144 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b8192 : iterate 1048576 c6144 2048 = c8192 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b10240 : iterate 1048576 c8192 2048 = c10240 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b12288 : iterate 1048576 c10240 2048 = c12288 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b14336 : iterate 1048576 c12288 2048 = c14336 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b16384 : iterate 1048576 c14336 2048 = c16384 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b18432 : iterate 1048576 c16384 2048 = c18432 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b20480 : iterate 1048576 c18432 2048 = c20480 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b22528 : iterate 1048576 c20480 2048 = c22528 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b24576 : iterate 1048576 c22528 2048 = c24576 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b26624 : iterate 1048576 c24576 2048 = c26624 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b28672 : iterate 1048576 c26624 2048 = c28672 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b30720 : iterate 1048576 c28672 2048 = c30720 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b32768 : iterate 1048576 c30720 2048 = c32768 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b34816 : iterate 1048576 c32768 2048 = c34816 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b36864 : iterate 1048576 c34816 2048 = c36864 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b38912 : iterate 1048576 c36864 2048 = c38912 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b40960 : iterate 1048576 c38912 2048 = c40960 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b43008 : iterate 1048576 c40960 2048 = c43008 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b45056 : iterate 1048576 c43008 2048 = c45056 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b47104 : iterate 1048576 c45056 2048 = c47104 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b49152 : iterate 1048576 c47104 2048 = c49152 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b51200 : iterate 1048576 c49152 2048 = c51200 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b53248 : iterate 1048576 c51200 2048 = c53248 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b55296 : iterate 1048576 c53248 2048 = c55296 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b57344 : iterate 1048576 c55296 2048 = c57344 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b59392 : iterate 1048576 c57344 2048 = c59392 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b61440 : iterate 1048576 c59392 2048 = c61440 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b63488 : iterate 1048576 c61440 2048 = c63488 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b65536 : iterate 1048576 c63488 2048 = c65536 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b67584 : iterate 1048576 c65536 2048 = c67584 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b69632 : iterate 1048576 c67584 2048 = c69632 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b71680 : iterate 1048576 c69632 2048 = c71680 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b73728 : iterate 1048576 c71680 2048 = c73728 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b75776 : iterate 1048576 c73728 2048 = c75776 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b77824 : iterate 1048576 c75776 2048 = c77824 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b79872 : iterate 1048576 c77824 2048 = c79872 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b81920 : iterate 1048576 c79872 2048 = c81920 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b83968 : iterate 1048576 c81920 2048 = c83968 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b86016 : iterate 1048576 c83968 2048 = c86016 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b88064 : iterate 1048576 c86016 2048 = c88064 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b90112 : iterate 1048576 c88064 2048 = c90112 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b92160 : iterate 1048576 c90112 2048 = c92160 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b94208 : iterate 1048576 c92160 2048 = c94208 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b96256 : iterate 1048576 c94208 2048 = c96256 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b98304 : iterate 1048576 c96256 2048 = c98304 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b100352 : iterate 1048576 c98304 2048 = c100352 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b102400 : iterate 1048576 c100352 2048 = c102400 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b104448 : iterate 1048576 c102400 2048 = c104448 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b106496 : iterate 1048576 c104448 2048 = c106496 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b108544 : iterate 1048576 c106496 2048 = c108544 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b110592 : iterate 1048576 c108544 2048 = c110592 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b112640 : iterate 1048576 c110592 2048 = c112640 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b114688 : iterate 1048576 c112640 2048 = c114688 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b116736 : iterate 1048576 c114688 2048 = c116736 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b118784 : iterate 1048576 c116736 2048 = c118784 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b120832 : iterate 1048576 c118784 2048 = c120832 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b122880 : iterate 1048576 c120832 2048 = c122880 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b124928 : iterate 1048576 c122880 2048 = c124928 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b126976 : iterate 1048576 c124928 2048 = c126976 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b129024 : iterate 1048576 c126976 2048 = c129024 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b131072 : iterate 1048576 c129024 2048 = c131072 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b133120 : iterate 1048576 c131072 2048 = c133120 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b135168 : iterate 1048576 c133120 2048 = c135168 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b137216 : iterate 1048576 c135168 2048 = c137216 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b139264 : iterate 1048576 c137216 2048 = c139264 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b141312 : iterate 1048576 c139264 2048 = c141312 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b143360 : iterate 1048576 c141312 2048 = c143360 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b145408 : iterate 1048576 c143360 2048 = c145408 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b147456 : iterate 1048576 c145408 2048 = c147456 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b149504 : iterate 1048576 c147456 2048 = c149504 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b151552 : iterate 1048576 c149504 2048 = c151552 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b153600 : iterate 1048576 c151552 2048 = c153600 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b155648 : iterate 1048576 c153600 2048 = c155648 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b157696 : iterate 1048576 c155648 2048 = c157696 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b159744 : iterate 1048576 c157696 2048 = c159744 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b161792 : iterate 1048576 c159744 2048 = c161792 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b163840 : iterate 1048576 c161792 2048 = c163840 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b165888 : iterate 1048576 c163840 2048 = c165888 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b167936 : iterate 1048576 c165888 2048 = c167936 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b169984 : iterate 1048576 c167936 2048 = c169984 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b172032 : iterate 1048576 c169984 2048 = c172032 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b174080 : iterate 1048576 c172032 2048 = c174080 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b176128 : iterate 1048576 c174080 2048 = c176128 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b178176 : iterate 1048576 c176128 2048 = c178176 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b180224 : iterate 1048576 c178176 2048 = c180224 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b182272 : iterate 1048576 c180224 2048 = c182272 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b184320 : iterate 1048576 c182272 2048 = c184320 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b186368 : iterate 1048576 c184320 2048 = c186368 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b188416 : iterate 1048576 c186368 2048 = c188416 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b190464 : iterate 1048576 c188416 2048 = c190464 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b192512 : iterate 1048576 c190464 2048 = c192512 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b194560 : iterate 1048576 c192512 2048 = c194560 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b196608 : iterate 1048576 c194560 2048 = c196608 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b198656 : iterate 1048576 c196608 2048 = c198656 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b200704 : iterate 1048576 c198656 2048 = c200704 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b202752 : iterate 1048576 c200704 2048 = c202752 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b204800 : iterate 1048576 c202752 2048 = c204800 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b206848 : iterate 1048576 c204800 2048 = c206848 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b208896 : iterate 1048576 c206848 2048 = c208896 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b210944 : iterate 1048576 c208896 2048 = c210944 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b212992 : iterate 1048576 c210944 2048 = c212992 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b215040 : iterate 1048576 c212992 2048 = c215040 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b217088 : iterate 1048576 c215040 2048 = c217088 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b219136 : iterate 1048576 c217088 2048 = c219136 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b221184 : iterate 1048576 c219136 2048 = c221184 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b223232 : iterate 1048576 c221184 2048 = c223232 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b225280 : iterate 1048576 c223232 2048 = c225280 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b227328 : iterate 1048576 c225280 2048 = c227328 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b229376 : iterate 1048576 c227328 2048 = c229376 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b231424 : iterate 1048576 c229376 2048 = c231424 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b233472 : iterate 1048576 c231424 2048 = c233472 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b235520 : iterate 1048576 c233472 2048 = c235520 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b237568 : iterate 1048576 c235520 2048 = c237568 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b239616 : iterate 1048576 c237568 2048 = c239616 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b241664 : iterate 1048576 c239616 2048 = c241664 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b243712 : iterate 1048576 c241664 2048 = c243712 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b245760 : iterate 1048576 c243712 2048 = c245760 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b247808 : iterate 1048576 c245760 2048 = c247808 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b249856 : iterate 1048576 c247808 2048 = c249856 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b251904 : iterate 1048576 c249856 2048 = c251904 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b253952 : iterate 1048576 c251904 2048 = c253952 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b256000 : iterate 1048576 c253952 2048 = c256000 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b258048 : iterate 1048576 c256000 2048 = c258048 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b260096 : iterate 1048576 c258048 2048 = c260096 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b262144 : iterate 1048576 c260096 2048 = c262144 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b264192 : iterate 1048576 c262144 2048 = c264192 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b266240 : iterate 1048576 c264192 2048 = c266240 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b268288 : iterate 1048576 c266240 2048 = c268288 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b270336 : iterate 1048576 c268288 2048 = c270336 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b272384 : iterate 1048576 c270336 2048 = c272384 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b274432 : iterate 1048576 c272384 2048 = c274432 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b276480 : iterate 1048576 c274432 2048 = c276480 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b278528 : iterate 1048576 c276480 2048 = c278528 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b280576 : iterate 1048576 c278528 2048 = c280576 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b282624 : iterate 1048576 c280576 2048 = c282624 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b284672 : iterate 1048576 c282624 2048 = c284672 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b286720 : iterate 1048576 c284672 2048 = c286720 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b288768 : iterate 1048576 c286720 2048 = c288768 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b290816 : iterate 1048576 c288768 2048 = c290816 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b292864 : iterate 1048576 c290816 2048 = c292864 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b294912 : iterate 1048576 c292864 2048 = c294912 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b296960 : iterate 1048576 c294912 2048 = c296960 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b299008 : iterate 1048576 c296960 2048 = c299008 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b301056 : iterate 1048576 c299008 2048 = c301056 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b303104 : iterate 1048576 c301056 2048 = c303104 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b305152 : iterate 1048576 c303104 2048 = c305152 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b307200 : iterate 1048576 c305152 2048 = c307200 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b309248 : iterate 1048576 c307200 2048 = c309248 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b311296 : iterate 1048576 c309248 2048 = c311296 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b313344 : iterate 1048576 c311296 2048 = c313344 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b315392 : iterate 1048576 c313344 2048 = c315392 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b317440 : iterate 1048576 c315392 2048 = c317440 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b319488 : iterate 1048576 c317440 2048 = c319488 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b321536 : iterate 1048576 c319488 2048 = c321536 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b323584 : iterate 1048576 c321536 2048 = c323584 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b325632 : iterate 1048576 c323584 2048 = c325632 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b327680 : iterate 1048576 c325632 2048 = c327680 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b329728 : iterate 1048576 c327680 2048 = c329728 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b331776 : iterate 1048576 c329728 2048 = c331776 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b333824 : iterate 1048576 c331776 2048 = c333824 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b335872 : iterate 1048576 c333824 2048 = c335872 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b337920 : iterate 1048576 c335872 2048 = c337920 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b339968 : iterate 1048576 c337920 2048 = c339968 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b342016 : iterate 1048576 c339968 2048 = c342016 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b344064 : iterate 1048576 c342016 2048 = c344064 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b346112 : iterate 1048576 c344064 2048 = c346112 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b348160 : iterate 1048576 c346112 2048 = c348160 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b350208 : iterate 1048576 c348160 2048 = c350208 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b352256 : iterate 1048576 c350208 2048 = c352256 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b354304 : iterate 1048576 c352256 2048 = c354304 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b356352 : iterate 1048576 c354304 2048 = c356352 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b358400 : iterate 1048576 c356352 2048 = c358400 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b360448 : iterate 1048576 c358400 2048 = c360448 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b362496 : iterate 1048576 c360448 2048 = c362496 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b364544 : iterate 1048576 c362496 2048 = c364544 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b366592 : iterate 1048576 c364544 2048 = c366592 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b368640 : iterate 1048576 c366592 2048 = c368640 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b370688 : iterate 1048576 c368640 2048 = c370688 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b372736 : iterate 1048576 c370688 2048 = c372736 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b374784 : iterate 1048576 c372736 2048 = c374784 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b376832 : iterate 1048576 c374784 2048 = c376832 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b378880 : iterate 1048576 c376832 2048 = c378880 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b380928 : iterate 1048576 c378880 2048 = c380928 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b382976 : iterate 1048576 c380928 2048 = c382976 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b385024 : iterate 1048576 c382976 2048 = c385024 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b387072 : iterate 1048576 c385024 2048 = c387072 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b389120 : iterate 1048576 c387072 2048 = c389120 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b391168 : iterate 1048576 c389120 2048 = c391168 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b393216 : iterate 1048576 c391168 2048 = c393216 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b395264 : iterate 1048576 c393216 2048 = c395264 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b397312 : iterate 1048576 c395264 2048 = c397312 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b399360 : iterate 1048576 c397312 2048 = c399360 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b401408 : iterate 1048576 c399360 2048 = c401408 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b403456 : iterate 1048576 c401408 2048 = c403456 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b405504 : iterate 1048576 c403456 2048 = c405504 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b407552 : iterate 1048576 c405504 2048 = c407552 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b409600 : iterate 1048576 c407552 2048 = c409600 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b411648 : iterate 1048576 c409600 2048 = c411648 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b413696 : iterate 1048576 c411648 2048 = c413696 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b415744 : iterate 1048576 c413696 2048 = c415744 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b417792 : iterate 1048576 c415744 2048 = c417792 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b419840 : iterate 1048576 c417792 2048 = c419840 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b421888 : iterate 1048576 c419840 2048 = c421888 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b423936 : iterate 1048576 c421888 2048 = c423936 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b425984 : iterate 1048576 c423936 2048 = c425984 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b428032 : iterate 1048576 c425984 2048 = c428032 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b430080 : iterate 1048576 c428032 2048 = c430080 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b432128 : iterate 1048576 c430080 2048 = c432128 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b434176 : iterate 1048576 c432128 2048 = c434176 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b436224 : iterate 1048576 c434176 2048 = c436224 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b438272 : iterate 1048576 c436224 2048 = c438272 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b440320 : iterate 1048576 c438272 2048 = c440320 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b442368 : iterate 1048576 c440320 2048 = c442368 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b444416 : iterate 1048576 c442368 2048 = c444416 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b446464 : iterate 1048576 c444416 2048 = c446464 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b448512 : iterate 1048576 c446464 2048 = c448512 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b450560 : iterate 1048576 c448512 2048 = c450560 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b452608 : iterate 1048576 c450560 2048 = c452608 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b454656 : iterate 1048576 c452608 2048 = c454656 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b456704 : iterate 1048576 c454656 2048 = c456704 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b458752 : iterate 1048576 c456704 2048 = c458752 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b460800 : iterate 1048576 c458752 2048 = c460800 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b462848 : iterate 1048576 c460800 2048 = c462848 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b464896 : iterate 1048576 c462848 2048 = c464896 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b466944 : iterate 1048576 c464896 2048 = c466944 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b468992 : iterate 1048576 c466944 2048 = c468992 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b471040 : iterate 1048576 c468992 2048 = c471040 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b473088 : iterate 1048576 c471040 2048 = c473088 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b475136 : iterate 1048576 c473088 2048 = c475136 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b477184 : iterate 1048576 c475136 2048 = c477184 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b479232 : iterate 1048576 c477184 2048 = c479232 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b481280 : iterate 1048576 c479232 2048 = c481280 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b483328 : iterate 1048576 c481280 2048 = c483328 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b485376 : iterate 1048576 c483328 2048 = c485376 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b487424 : iterate 1048576 c485376 2048 = c487424 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b489472 : iterate 1048576 c487424 2048 = c489472 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b491520 : iterate 1048576 c489472 2048 = c491520 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b493568 : iterate 1048576 c491520 2048 = c493568 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b495616 : iterate 1048576 c493568 2048 = c495616 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b497664 : iterate 1048576 c495616 2048 = c497664 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b499712 : iterate 1048576 c497664 2048 = c499712 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b501760 : iterate 1048576 c499712 2048 = c501760 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b503808 : iterate 1048576 c501760 2048 = c503808 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b505856 : iterate 1048576 c503808 2048 = c505856 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b507904 : iterate 1048576 c505856 2048 = c507904 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b509952 : iterate 1048576 c507904 2048 = c509952 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b512000 : iterate 1048576 c509952 2048 = c512000 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b514048 : iterate 1048576 c512000 2048 = c514048 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b516096 : iterate 1048576 c514048 2048 = c516096 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b518144 : iterate 1048576 c516096 2048 = c518144 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b520192 : iterate 1048576 c518144 2048 = c520192 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b522240 : iterate 1048576 c520192 2048 = c522240 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b524288 : iterate 1048576 c522240 2048 = c524288 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b526336 : iterate 1048576 c524288 2048 = c526336 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b528384 : iterate 1048576 c526336 2048 = c528384 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b530432 : iterate 1048576 c528384 2048 = c530432 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b532480 : iterate 1048576 c530432 2048 = c532480 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b534528 : iterate 1048576 c532480 2048 = c534528 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b536576 : iterate 1048576 c534528 2048 = c536576 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b538624 : iterate 1048576 c536576 2048 = c538624 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b540672 : iterate 1048576 c538624 2048 = c540672 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b542720 : iterate 1048576 c540672 2048 = c542720 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b544768 : iterate 1048576 c542720 2048 = c544768 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b546816 : iterate 1048576 c544768 2048 = c546816 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b548864 : iterate 1048576 c546816 2048 = c548864 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b550912 : iterate 1048576 c548864 2048 = c550912 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b552960 : iterate 1048576 c550912 2048 = c552960 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b555008 : iterate 1048576 c552960 2048 = c555008 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b557056 : iterate 1048576 c555008 2048 = c557056 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b559104 : iterate 1048576 c557056 2048 = c559104 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b561152 : iterate 1048576 c559104 2048 = c561152 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b563200 : iterate 1048576 c561152 2048 = c563200 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b565248 : iterate 1048576 c563200 2048 = c565248 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b567296 : iterate 1048576 c565248 2048 = c567296 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b569344 : iterate 1048576 c567296 2048 = c569344 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b571392 : iterate 1048576 c569344 2048 = c571392 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b573440 : iterate 1048576 c571392 2048 = c573440 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b575488 : iterate 1048576 c573440 2048 = c575488 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b577536 : iterate 1048576 c575488 2048 = c577536 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b579584 : iterate 1048576 c577536 2048 = c579584 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b581632 : iterate 1048576 c579584 2048 = c581632 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b583680 : iterate 1048576 c581632 2048 = c583680 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b585728 : iterate 1048576 c583680 2048 = c585728 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b587776 : iterate 1048576 c585728 2048 = c587776 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b589824 : iterate 1048576 c587776 2048 = c589824 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b591872 : iterate 1048576 c589824 2048 = c591872 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b593920 : iterate 1048576 c591872 2048 = c593920 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b595968 : iterate 1048576 c593920 2048 = c595968 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b598016 : iterate 1048576 c595968 2048 = c598016 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b600064 : iterate 1048576 c598016 2048 = c600064 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b602112 : iterate 1048576 c600064 2048 = c602112 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b604160 : iterate 1048576 c602112 2048 = c604160 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b606208 : iterate 1048576 c604160 2048 = c606208 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b608256 : iterate 1048576 c606208 2048 = c608256 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b610304 : iterate 1048576 c608256 2048 = c610304 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b612352 : iterate 1048576 c610304 2048 = c612352 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b614400 : iterate 1048576 c612352 2048 = c614400 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b616448 : iterate 1048576 c614400 2048 = c616448 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b618496 : iterate 1048576 c616448 2048 = c618496 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b620544 : iterate 1048576 c618496 2048 = c620544 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b622592 : iterate 1048576 c620544 2048 = c622592 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b624640 : iterate 1048576 c622592 2048 = c624640 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b626688 : iterate 1048576 c624640 2048 = c626688 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b628736 : iterate 1048576 c626688 2048 = c628736 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b630784 : iterate 1048576 c628736 2048 = c630784 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b632832 : iterate 1048576 c630784 2048 = c632832 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b634880 : iterate 1048576 c632832 2048 = c634880 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b636928 : iterate 1048576 c634880 2048 = c636928 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem b638975 : iterate 1048576 c636928 2047 = c638975 := by decide +kernel
private theorem r2048 : iterate 1048576 c0 2048 = c2048 := by
  exact b2048
private theorem r4096 : iterate 1048576 c0 4096 = c4096 := by
  change iterate 1048576 c0 (2048+2048) = _
  rw [iterate_add,r2048]
  exact b4096
private theorem r6144 : iterate 1048576 c0 6144 = c6144 := by
  change iterate 1048576 c0 (4096+2048) = _
  rw [iterate_add,r4096]
  exact b6144
private theorem r8192 : iterate 1048576 c0 8192 = c8192 := by
  change iterate 1048576 c0 (6144+2048) = _
  rw [iterate_add,r6144]
  exact b8192
private theorem r10240 : iterate 1048576 c0 10240 = c10240 := by
  change iterate 1048576 c0 (8192+2048) = _
  rw [iterate_add,r8192]
  exact b10240
private theorem r12288 : iterate 1048576 c0 12288 = c12288 := by
  change iterate 1048576 c0 (10240+2048) = _
  rw [iterate_add,r10240]
  exact b12288
private theorem r14336 : iterate 1048576 c0 14336 = c14336 := by
  change iterate 1048576 c0 (12288+2048) = _
  rw [iterate_add,r12288]
  exact b14336
private theorem r16384 : iterate 1048576 c0 16384 = c16384 := by
  change iterate 1048576 c0 (14336+2048) = _
  rw [iterate_add,r14336]
  exact b16384
private theorem r18432 : iterate 1048576 c0 18432 = c18432 := by
  change iterate 1048576 c0 (16384+2048) = _
  rw [iterate_add,r16384]
  exact b18432
private theorem r20480 : iterate 1048576 c0 20480 = c20480 := by
  change iterate 1048576 c0 (18432+2048) = _
  rw [iterate_add,r18432]
  exact b20480
private theorem r22528 : iterate 1048576 c0 22528 = c22528 := by
  change iterate 1048576 c0 (20480+2048) = _
  rw [iterate_add,r20480]
  exact b22528
private theorem r24576 : iterate 1048576 c0 24576 = c24576 := by
  change iterate 1048576 c0 (22528+2048) = _
  rw [iterate_add,r22528]
  exact b24576
private theorem r26624 : iterate 1048576 c0 26624 = c26624 := by
  change iterate 1048576 c0 (24576+2048) = _
  rw [iterate_add,r24576]
  exact b26624
private theorem r28672 : iterate 1048576 c0 28672 = c28672 := by
  change iterate 1048576 c0 (26624+2048) = _
  rw [iterate_add,r26624]
  exact b28672
private theorem r30720 : iterate 1048576 c0 30720 = c30720 := by
  change iterate 1048576 c0 (28672+2048) = _
  rw [iterate_add,r28672]
  exact b30720
private theorem r32768 : iterate 1048576 c0 32768 = c32768 := by
  change iterate 1048576 c0 (30720+2048) = _
  rw [iterate_add,r30720]
  exact b32768
private theorem r34816 : iterate 1048576 c0 34816 = c34816 := by
  change iterate 1048576 c0 (32768+2048) = _
  rw [iterate_add,r32768]
  exact b34816
private theorem r36864 : iterate 1048576 c0 36864 = c36864 := by
  change iterate 1048576 c0 (34816+2048) = _
  rw [iterate_add,r34816]
  exact b36864
private theorem r38912 : iterate 1048576 c0 38912 = c38912 := by
  change iterate 1048576 c0 (36864+2048) = _
  rw [iterate_add,r36864]
  exact b38912
private theorem r40960 : iterate 1048576 c0 40960 = c40960 := by
  change iterate 1048576 c0 (38912+2048) = _
  rw [iterate_add,r38912]
  exact b40960
private theorem r43008 : iterate 1048576 c0 43008 = c43008 := by
  change iterate 1048576 c0 (40960+2048) = _
  rw [iterate_add,r40960]
  exact b43008
private theorem r45056 : iterate 1048576 c0 45056 = c45056 := by
  change iterate 1048576 c0 (43008+2048) = _
  rw [iterate_add,r43008]
  exact b45056
private theorem r47104 : iterate 1048576 c0 47104 = c47104 := by
  change iterate 1048576 c0 (45056+2048) = _
  rw [iterate_add,r45056]
  exact b47104
private theorem r49152 : iterate 1048576 c0 49152 = c49152 := by
  change iterate 1048576 c0 (47104+2048) = _
  rw [iterate_add,r47104]
  exact b49152
private theorem r51200 : iterate 1048576 c0 51200 = c51200 := by
  change iterate 1048576 c0 (49152+2048) = _
  rw [iterate_add,r49152]
  exact b51200
private theorem r53248 : iterate 1048576 c0 53248 = c53248 := by
  change iterate 1048576 c0 (51200+2048) = _
  rw [iterate_add,r51200]
  exact b53248
private theorem r55296 : iterate 1048576 c0 55296 = c55296 := by
  change iterate 1048576 c0 (53248+2048) = _
  rw [iterate_add,r53248]
  exact b55296
private theorem r57344 : iterate 1048576 c0 57344 = c57344 := by
  change iterate 1048576 c0 (55296+2048) = _
  rw [iterate_add,r55296]
  exact b57344
private theorem r59392 : iterate 1048576 c0 59392 = c59392 := by
  change iterate 1048576 c0 (57344+2048) = _
  rw [iterate_add,r57344]
  exact b59392
private theorem r61440 : iterate 1048576 c0 61440 = c61440 := by
  change iterate 1048576 c0 (59392+2048) = _
  rw [iterate_add,r59392]
  exact b61440
private theorem r63488 : iterate 1048576 c0 63488 = c63488 := by
  change iterate 1048576 c0 (61440+2048) = _
  rw [iterate_add,r61440]
  exact b63488
private theorem r65536 : iterate 1048576 c0 65536 = c65536 := by
  change iterate 1048576 c0 (63488+2048) = _
  rw [iterate_add,r63488]
  exact b65536
private theorem r67584 : iterate 1048576 c0 67584 = c67584 := by
  change iterate 1048576 c0 (65536+2048) = _
  rw [iterate_add,r65536]
  exact b67584
private theorem r69632 : iterate 1048576 c0 69632 = c69632 := by
  change iterate 1048576 c0 (67584+2048) = _
  rw [iterate_add,r67584]
  exact b69632
private theorem r71680 : iterate 1048576 c0 71680 = c71680 := by
  change iterate 1048576 c0 (69632+2048) = _
  rw [iterate_add,r69632]
  exact b71680
private theorem r73728 : iterate 1048576 c0 73728 = c73728 := by
  change iterate 1048576 c0 (71680+2048) = _
  rw [iterate_add,r71680]
  exact b73728
private theorem r75776 : iterate 1048576 c0 75776 = c75776 := by
  change iterate 1048576 c0 (73728+2048) = _
  rw [iterate_add,r73728]
  exact b75776
private theorem r77824 : iterate 1048576 c0 77824 = c77824 := by
  change iterate 1048576 c0 (75776+2048) = _
  rw [iterate_add,r75776]
  exact b77824
private theorem r79872 : iterate 1048576 c0 79872 = c79872 := by
  change iterate 1048576 c0 (77824+2048) = _
  rw [iterate_add,r77824]
  exact b79872
private theorem r81920 : iterate 1048576 c0 81920 = c81920 := by
  change iterate 1048576 c0 (79872+2048) = _
  rw [iterate_add,r79872]
  exact b81920
private theorem r83968 : iterate 1048576 c0 83968 = c83968 := by
  change iterate 1048576 c0 (81920+2048) = _
  rw [iterate_add,r81920]
  exact b83968
private theorem r86016 : iterate 1048576 c0 86016 = c86016 := by
  change iterate 1048576 c0 (83968+2048) = _
  rw [iterate_add,r83968]
  exact b86016
private theorem r88064 : iterate 1048576 c0 88064 = c88064 := by
  change iterate 1048576 c0 (86016+2048) = _
  rw [iterate_add,r86016]
  exact b88064
private theorem r90112 : iterate 1048576 c0 90112 = c90112 := by
  change iterate 1048576 c0 (88064+2048) = _
  rw [iterate_add,r88064]
  exact b90112
private theorem r92160 : iterate 1048576 c0 92160 = c92160 := by
  change iterate 1048576 c0 (90112+2048) = _
  rw [iterate_add,r90112]
  exact b92160
private theorem r94208 : iterate 1048576 c0 94208 = c94208 := by
  change iterate 1048576 c0 (92160+2048) = _
  rw [iterate_add,r92160]
  exact b94208
private theorem r96256 : iterate 1048576 c0 96256 = c96256 := by
  change iterate 1048576 c0 (94208+2048) = _
  rw [iterate_add,r94208]
  exact b96256
private theorem r98304 : iterate 1048576 c0 98304 = c98304 := by
  change iterate 1048576 c0 (96256+2048) = _
  rw [iterate_add,r96256]
  exact b98304
private theorem r100352 : iterate 1048576 c0 100352 = c100352 := by
  change iterate 1048576 c0 (98304+2048) = _
  rw [iterate_add,r98304]
  exact b100352
private theorem r102400 : iterate 1048576 c0 102400 = c102400 := by
  change iterate 1048576 c0 (100352+2048) = _
  rw [iterate_add,r100352]
  exact b102400
private theorem r104448 : iterate 1048576 c0 104448 = c104448 := by
  change iterate 1048576 c0 (102400+2048) = _
  rw [iterate_add,r102400]
  exact b104448
private theorem r106496 : iterate 1048576 c0 106496 = c106496 := by
  change iterate 1048576 c0 (104448+2048) = _
  rw [iterate_add,r104448]
  exact b106496
private theorem r108544 : iterate 1048576 c0 108544 = c108544 := by
  change iterate 1048576 c0 (106496+2048) = _
  rw [iterate_add,r106496]
  exact b108544
private theorem r110592 : iterate 1048576 c0 110592 = c110592 := by
  change iterate 1048576 c0 (108544+2048) = _
  rw [iterate_add,r108544]
  exact b110592
private theorem r112640 : iterate 1048576 c0 112640 = c112640 := by
  change iterate 1048576 c0 (110592+2048) = _
  rw [iterate_add,r110592]
  exact b112640
private theorem r114688 : iterate 1048576 c0 114688 = c114688 := by
  change iterate 1048576 c0 (112640+2048) = _
  rw [iterate_add,r112640]
  exact b114688
private theorem r116736 : iterate 1048576 c0 116736 = c116736 := by
  change iterate 1048576 c0 (114688+2048) = _
  rw [iterate_add,r114688]
  exact b116736
private theorem r118784 : iterate 1048576 c0 118784 = c118784 := by
  change iterate 1048576 c0 (116736+2048) = _
  rw [iterate_add,r116736]
  exact b118784
private theorem r120832 : iterate 1048576 c0 120832 = c120832 := by
  change iterate 1048576 c0 (118784+2048) = _
  rw [iterate_add,r118784]
  exact b120832
private theorem r122880 : iterate 1048576 c0 122880 = c122880 := by
  change iterate 1048576 c0 (120832+2048) = _
  rw [iterate_add,r120832]
  exact b122880
private theorem r124928 : iterate 1048576 c0 124928 = c124928 := by
  change iterate 1048576 c0 (122880+2048) = _
  rw [iterate_add,r122880]
  exact b124928
private theorem r126976 : iterate 1048576 c0 126976 = c126976 := by
  change iterate 1048576 c0 (124928+2048) = _
  rw [iterate_add,r124928]
  exact b126976
private theorem r129024 : iterate 1048576 c0 129024 = c129024 := by
  change iterate 1048576 c0 (126976+2048) = _
  rw [iterate_add,r126976]
  exact b129024
private theorem r131072 : iterate 1048576 c0 131072 = c131072 := by
  change iterate 1048576 c0 (129024+2048) = _
  rw [iterate_add,r129024]
  exact b131072
private theorem r133120 : iterate 1048576 c0 133120 = c133120 := by
  change iterate 1048576 c0 (131072+2048) = _
  rw [iterate_add,r131072]
  exact b133120
private theorem r135168 : iterate 1048576 c0 135168 = c135168 := by
  change iterate 1048576 c0 (133120+2048) = _
  rw [iterate_add,r133120]
  exact b135168
private theorem r137216 : iterate 1048576 c0 137216 = c137216 := by
  change iterate 1048576 c0 (135168+2048) = _
  rw [iterate_add,r135168]
  exact b137216
private theorem r139264 : iterate 1048576 c0 139264 = c139264 := by
  change iterate 1048576 c0 (137216+2048) = _
  rw [iterate_add,r137216]
  exact b139264
private theorem r141312 : iterate 1048576 c0 141312 = c141312 := by
  change iterate 1048576 c0 (139264+2048) = _
  rw [iterate_add,r139264]
  exact b141312
private theorem r143360 : iterate 1048576 c0 143360 = c143360 := by
  change iterate 1048576 c0 (141312+2048) = _
  rw [iterate_add,r141312]
  exact b143360
private theorem r145408 : iterate 1048576 c0 145408 = c145408 := by
  change iterate 1048576 c0 (143360+2048) = _
  rw [iterate_add,r143360]
  exact b145408
private theorem r147456 : iterate 1048576 c0 147456 = c147456 := by
  change iterate 1048576 c0 (145408+2048) = _
  rw [iterate_add,r145408]
  exact b147456
private theorem r149504 : iterate 1048576 c0 149504 = c149504 := by
  change iterate 1048576 c0 (147456+2048) = _
  rw [iterate_add,r147456]
  exact b149504
private theorem r151552 : iterate 1048576 c0 151552 = c151552 := by
  change iterate 1048576 c0 (149504+2048) = _
  rw [iterate_add,r149504]
  exact b151552
private theorem r153600 : iterate 1048576 c0 153600 = c153600 := by
  change iterate 1048576 c0 (151552+2048) = _
  rw [iterate_add,r151552]
  exact b153600
private theorem r155648 : iterate 1048576 c0 155648 = c155648 := by
  change iterate 1048576 c0 (153600+2048) = _
  rw [iterate_add,r153600]
  exact b155648
private theorem r157696 : iterate 1048576 c0 157696 = c157696 := by
  change iterate 1048576 c0 (155648+2048) = _
  rw [iterate_add,r155648]
  exact b157696
private theorem r159744 : iterate 1048576 c0 159744 = c159744 := by
  change iterate 1048576 c0 (157696+2048) = _
  rw [iterate_add,r157696]
  exact b159744
private theorem r161792 : iterate 1048576 c0 161792 = c161792 := by
  change iterate 1048576 c0 (159744+2048) = _
  rw [iterate_add,r159744]
  exact b161792
private theorem r163840 : iterate 1048576 c0 163840 = c163840 := by
  change iterate 1048576 c0 (161792+2048) = _
  rw [iterate_add,r161792]
  exact b163840
private theorem r165888 : iterate 1048576 c0 165888 = c165888 := by
  change iterate 1048576 c0 (163840+2048) = _
  rw [iterate_add,r163840]
  exact b165888
private theorem r167936 : iterate 1048576 c0 167936 = c167936 := by
  change iterate 1048576 c0 (165888+2048) = _
  rw [iterate_add,r165888]
  exact b167936
private theorem r169984 : iterate 1048576 c0 169984 = c169984 := by
  change iterate 1048576 c0 (167936+2048) = _
  rw [iterate_add,r167936]
  exact b169984
private theorem r172032 : iterate 1048576 c0 172032 = c172032 := by
  change iterate 1048576 c0 (169984+2048) = _
  rw [iterate_add,r169984]
  exact b172032
private theorem r174080 : iterate 1048576 c0 174080 = c174080 := by
  change iterate 1048576 c0 (172032+2048) = _
  rw [iterate_add,r172032]
  exact b174080
private theorem r176128 : iterate 1048576 c0 176128 = c176128 := by
  change iterate 1048576 c0 (174080+2048) = _
  rw [iterate_add,r174080]
  exact b176128
private theorem r178176 : iterate 1048576 c0 178176 = c178176 := by
  change iterate 1048576 c0 (176128+2048) = _
  rw [iterate_add,r176128]
  exact b178176
private theorem r180224 : iterate 1048576 c0 180224 = c180224 := by
  change iterate 1048576 c0 (178176+2048) = _
  rw [iterate_add,r178176]
  exact b180224
private theorem r182272 : iterate 1048576 c0 182272 = c182272 := by
  change iterate 1048576 c0 (180224+2048) = _
  rw [iterate_add,r180224]
  exact b182272
private theorem r184320 : iterate 1048576 c0 184320 = c184320 := by
  change iterate 1048576 c0 (182272+2048) = _
  rw [iterate_add,r182272]
  exact b184320
private theorem r186368 : iterate 1048576 c0 186368 = c186368 := by
  change iterate 1048576 c0 (184320+2048) = _
  rw [iterate_add,r184320]
  exact b186368
private theorem r188416 : iterate 1048576 c0 188416 = c188416 := by
  change iterate 1048576 c0 (186368+2048) = _
  rw [iterate_add,r186368]
  exact b188416
private theorem r190464 : iterate 1048576 c0 190464 = c190464 := by
  change iterate 1048576 c0 (188416+2048) = _
  rw [iterate_add,r188416]
  exact b190464
private theorem r192512 : iterate 1048576 c0 192512 = c192512 := by
  change iterate 1048576 c0 (190464+2048) = _
  rw [iterate_add,r190464]
  exact b192512
private theorem r194560 : iterate 1048576 c0 194560 = c194560 := by
  change iterate 1048576 c0 (192512+2048) = _
  rw [iterate_add,r192512]
  exact b194560
private theorem r196608 : iterate 1048576 c0 196608 = c196608 := by
  change iterate 1048576 c0 (194560+2048) = _
  rw [iterate_add,r194560]
  exact b196608
private theorem r198656 : iterate 1048576 c0 198656 = c198656 := by
  change iterate 1048576 c0 (196608+2048) = _
  rw [iterate_add,r196608]
  exact b198656
private theorem r200704 : iterate 1048576 c0 200704 = c200704 := by
  change iterate 1048576 c0 (198656+2048) = _
  rw [iterate_add,r198656]
  exact b200704
private theorem r202752 : iterate 1048576 c0 202752 = c202752 := by
  change iterate 1048576 c0 (200704+2048) = _
  rw [iterate_add,r200704]
  exact b202752
private theorem r204800 : iterate 1048576 c0 204800 = c204800 := by
  change iterate 1048576 c0 (202752+2048) = _
  rw [iterate_add,r202752]
  exact b204800
private theorem r206848 : iterate 1048576 c0 206848 = c206848 := by
  change iterate 1048576 c0 (204800+2048) = _
  rw [iterate_add,r204800]
  exact b206848
private theorem r208896 : iterate 1048576 c0 208896 = c208896 := by
  change iterate 1048576 c0 (206848+2048) = _
  rw [iterate_add,r206848]
  exact b208896
private theorem r210944 : iterate 1048576 c0 210944 = c210944 := by
  change iterate 1048576 c0 (208896+2048) = _
  rw [iterate_add,r208896]
  exact b210944
private theorem r212992 : iterate 1048576 c0 212992 = c212992 := by
  change iterate 1048576 c0 (210944+2048) = _
  rw [iterate_add,r210944]
  exact b212992
private theorem r215040 : iterate 1048576 c0 215040 = c215040 := by
  change iterate 1048576 c0 (212992+2048) = _
  rw [iterate_add,r212992]
  exact b215040
private theorem r217088 : iterate 1048576 c0 217088 = c217088 := by
  change iterate 1048576 c0 (215040+2048) = _
  rw [iterate_add,r215040]
  exact b217088
private theorem r219136 : iterate 1048576 c0 219136 = c219136 := by
  change iterate 1048576 c0 (217088+2048) = _
  rw [iterate_add,r217088]
  exact b219136
private theorem r221184 : iterate 1048576 c0 221184 = c221184 := by
  change iterate 1048576 c0 (219136+2048) = _
  rw [iterate_add,r219136]
  exact b221184
private theorem r223232 : iterate 1048576 c0 223232 = c223232 := by
  change iterate 1048576 c0 (221184+2048) = _
  rw [iterate_add,r221184]
  exact b223232
private theorem r225280 : iterate 1048576 c0 225280 = c225280 := by
  change iterate 1048576 c0 (223232+2048) = _
  rw [iterate_add,r223232]
  exact b225280
private theorem r227328 : iterate 1048576 c0 227328 = c227328 := by
  change iterate 1048576 c0 (225280+2048) = _
  rw [iterate_add,r225280]
  exact b227328
private theorem r229376 : iterate 1048576 c0 229376 = c229376 := by
  change iterate 1048576 c0 (227328+2048) = _
  rw [iterate_add,r227328]
  exact b229376
private theorem r231424 : iterate 1048576 c0 231424 = c231424 := by
  change iterate 1048576 c0 (229376+2048) = _
  rw [iterate_add,r229376]
  exact b231424
private theorem r233472 : iterate 1048576 c0 233472 = c233472 := by
  change iterate 1048576 c0 (231424+2048) = _
  rw [iterate_add,r231424]
  exact b233472
private theorem r235520 : iterate 1048576 c0 235520 = c235520 := by
  change iterate 1048576 c0 (233472+2048) = _
  rw [iterate_add,r233472]
  exact b235520
private theorem r237568 : iterate 1048576 c0 237568 = c237568 := by
  change iterate 1048576 c0 (235520+2048) = _
  rw [iterate_add,r235520]
  exact b237568
private theorem r239616 : iterate 1048576 c0 239616 = c239616 := by
  change iterate 1048576 c0 (237568+2048) = _
  rw [iterate_add,r237568]
  exact b239616
private theorem r241664 : iterate 1048576 c0 241664 = c241664 := by
  change iterate 1048576 c0 (239616+2048) = _
  rw [iterate_add,r239616]
  exact b241664
private theorem r243712 : iterate 1048576 c0 243712 = c243712 := by
  change iterate 1048576 c0 (241664+2048) = _
  rw [iterate_add,r241664]
  exact b243712
private theorem r245760 : iterate 1048576 c0 245760 = c245760 := by
  change iterate 1048576 c0 (243712+2048) = _
  rw [iterate_add,r243712]
  exact b245760
private theorem r247808 : iterate 1048576 c0 247808 = c247808 := by
  change iterate 1048576 c0 (245760+2048) = _
  rw [iterate_add,r245760]
  exact b247808
private theorem r249856 : iterate 1048576 c0 249856 = c249856 := by
  change iterate 1048576 c0 (247808+2048) = _
  rw [iterate_add,r247808]
  exact b249856
private theorem r251904 : iterate 1048576 c0 251904 = c251904 := by
  change iterate 1048576 c0 (249856+2048) = _
  rw [iterate_add,r249856]
  exact b251904
private theorem r253952 : iterate 1048576 c0 253952 = c253952 := by
  change iterate 1048576 c0 (251904+2048) = _
  rw [iterate_add,r251904]
  exact b253952
private theorem r256000 : iterate 1048576 c0 256000 = c256000 := by
  change iterate 1048576 c0 (253952+2048) = _
  rw [iterate_add,r253952]
  exact b256000
private theorem r258048 : iterate 1048576 c0 258048 = c258048 := by
  change iterate 1048576 c0 (256000+2048) = _
  rw [iterate_add,r256000]
  exact b258048
private theorem r260096 : iterate 1048576 c0 260096 = c260096 := by
  change iterate 1048576 c0 (258048+2048) = _
  rw [iterate_add,r258048]
  exact b260096
private theorem r262144 : iterate 1048576 c0 262144 = c262144 := by
  change iterate 1048576 c0 (260096+2048) = _
  rw [iterate_add,r260096]
  exact b262144
private theorem r264192 : iterate 1048576 c0 264192 = c264192 := by
  change iterate 1048576 c0 (262144+2048) = _
  rw [iterate_add,r262144]
  exact b264192
private theorem r266240 : iterate 1048576 c0 266240 = c266240 := by
  change iterate 1048576 c0 (264192+2048) = _
  rw [iterate_add,r264192]
  exact b266240
private theorem r268288 : iterate 1048576 c0 268288 = c268288 := by
  change iterate 1048576 c0 (266240+2048) = _
  rw [iterate_add,r266240]
  exact b268288
private theorem r270336 : iterate 1048576 c0 270336 = c270336 := by
  change iterate 1048576 c0 (268288+2048) = _
  rw [iterate_add,r268288]
  exact b270336
private theorem r272384 : iterate 1048576 c0 272384 = c272384 := by
  change iterate 1048576 c0 (270336+2048) = _
  rw [iterate_add,r270336]
  exact b272384
private theorem r274432 : iterate 1048576 c0 274432 = c274432 := by
  change iterate 1048576 c0 (272384+2048) = _
  rw [iterate_add,r272384]
  exact b274432
private theorem r276480 : iterate 1048576 c0 276480 = c276480 := by
  change iterate 1048576 c0 (274432+2048) = _
  rw [iterate_add,r274432]
  exact b276480
private theorem r278528 : iterate 1048576 c0 278528 = c278528 := by
  change iterate 1048576 c0 (276480+2048) = _
  rw [iterate_add,r276480]
  exact b278528
private theorem r280576 : iterate 1048576 c0 280576 = c280576 := by
  change iterate 1048576 c0 (278528+2048) = _
  rw [iterate_add,r278528]
  exact b280576
private theorem r282624 : iterate 1048576 c0 282624 = c282624 := by
  change iterate 1048576 c0 (280576+2048) = _
  rw [iterate_add,r280576]
  exact b282624
private theorem r284672 : iterate 1048576 c0 284672 = c284672 := by
  change iterate 1048576 c0 (282624+2048) = _
  rw [iterate_add,r282624]
  exact b284672
private theorem r286720 : iterate 1048576 c0 286720 = c286720 := by
  change iterate 1048576 c0 (284672+2048) = _
  rw [iterate_add,r284672]
  exact b286720
private theorem r288768 : iterate 1048576 c0 288768 = c288768 := by
  change iterate 1048576 c0 (286720+2048) = _
  rw [iterate_add,r286720]
  exact b288768
private theorem r290816 : iterate 1048576 c0 290816 = c290816 := by
  change iterate 1048576 c0 (288768+2048) = _
  rw [iterate_add,r288768]
  exact b290816
private theorem r292864 : iterate 1048576 c0 292864 = c292864 := by
  change iterate 1048576 c0 (290816+2048) = _
  rw [iterate_add,r290816]
  exact b292864
private theorem r294912 : iterate 1048576 c0 294912 = c294912 := by
  change iterate 1048576 c0 (292864+2048) = _
  rw [iterate_add,r292864]
  exact b294912
private theorem r296960 : iterate 1048576 c0 296960 = c296960 := by
  change iterate 1048576 c0 (294912+2048) = _
  rw [iterate_add,r294912]
  exact b296960
private theorem r299008 : iterate 1048576 c0 299008 = c299008 := by
  change iterate 1048576 c0 (296960+2048) = _
  rw [iterate_add,r296960]
  exact b299008
private theorem r301056 : iterate 1048576 c0 301056 = c301056 := by
  change iterate 1048576 c0 (299008+2048) = _
  rw [iterate_add,r299008]
  exact b301056
private theorem r303104 : iterate 1048576 c0 303104 = c303104 := by
  change iterate 1048576 c0 (301056+2048) = _
  rw [iterate_add,r301056]
  exact b303104
private theorem r305152 : iterate 1048576 c0 305152 = c305152 := by
  change iterate 1048576 c0 (303104+2048) = _
  rw [iterate_add,r303104]
  exact b305152
private theorem r307200 : iterate 1048576 c0 307200 = c307200 := by
  change iterate 1048576 c0 (305152+2048) = _
  rw [iterate_add,r305152]
  exact b307200
private theorem r309248 : iterate 1048576 c0 309248 = c309248 := by
  change iterate 1048576 c0 (307200+2048) = _
  rw [iterate_add,r307200]
  exact b309248
private theorem r311296 : iterate 1048576 c0 311296 = c311296 := by
  change iterate 1048576 c0 (309248+2048) = _
  rw [iterate_add,r309248]
  exact b311296
private theorem r313344 : iterate 1048576 c0 313344 = c313344 := by
  change iterate 1048576 c0 (311296+2048) = _
  rw [iterate_add,r311296]
  exact b313344
private theorem r315392 : iterate 1048576 c0 315392 = c315392 := by
  change iterate 1048576 c0 (313344+2048) = _
  rw [iterate_add,r313344]
  exact b315392
private theorem r317440 : iterate 1048576 c0 317440 = c317440 := by
  change iterate 1048576 c0 (315392+2048) = _
  rw [iterate_add,r315392]
  exact b317440
private theorem r319488 : iterate 1048576 c0 319488 = c319488 := by
  change iterate 1048576 c0 (317440+2048) = _
  rw [iterate_add,r317440]
  exact b319488
private theorem r321536 : iterate 1048576 c0 321536 = c321536 := by
  change iterate 1048576 c0 (319488+2048) = _
  rw [iterate_add,r319488]
  exact b321536
private theorem r323584 : iterate 1048576 c0 323584 = c323584 := by
  change iterate 1048576 c0 (321536+2048) = _
  rw [iterate_add,r321536]
  exact b323584
private theorem r325632 : iterate 1048576 c0 325632 = c325632 := by
  change iterate 1048576 c0 (323584+2048) = _
  rw [iterate_add,r323584]
  exact b325632
private theorem r327680 : iterate 1048576 c0 327680 = c327680 := by
  change iterate 1048576 c0 (325632+2048) = _
  rw [iterate_add,r325632]
  exact b327680
private theorem r329728 : iterate 1048576 c0 329728 = c329728 := by
  change iterate 1048576 c0 (327680+2048) = _
  rw [iterate_add,r327680]
  exact b329728
private theorem r331776 : iterate 1048576 c0 331776 = c331776 := by
  change iterate 1048576 c0 (329728+2048) = _
  rw [iterate_add,r329728]
  exact b331776
private theorem r333824 : iterate 1048576 c0 333824 = c333824 := by
  change iterate 1048576 c0 (331776+2048) = _
  rw [iterate_add,r331776]
  exact b333824
private theorem r335872 : iterate 1048576 c0 335872 = c335872 := by
  change iterate 1048576 c0 (333824+2048) = _
  rw [iterate_add,r333824]
  exact b335872
private theorem r337920 : iterate 1048576 c0 337920 = c337920 := by
  change iterate 1048576 c0 (335872+2048) = _
  rw [iterate_add,r335872]
  exact b337920
private theorem r339968 : iterate 1048576 c0 339968 = c339968 := by
  change iterate 1048576 c0 (337920+2048) = _
  rw [iterate_add,r337920]
  exact b339968
private theorem r342016 : iterate 1048576 c0 342016 = c342016 := by
  change iterate 1048576 c0 (339968+2048) = _
  rw [iterate_add,r339968]
  exact b342016
private theorem r344064 : iterate 1048576 c0 344064 = c344064 := by
  change iterate 1048576 c0 (342016+2048) = _
  rw [iterate_add,r342016]
  exact b344064
private theorem r346112 : iterate 1048576 c0 346112 = c346112 := by
  change iterate 1048576 c0 (344064+2048) = _
  rw [iterate_add,r344064]
  exact b346112
private theorem r348160 : iterate 1048576 c0 348160 = c348160 := by
  change iterate 1048576 c0 (346112+2048) = _
  rw [iterate_add,r346112]
  exact b348160
private theorem r350208 : iterate 1048576 c0 350208 = c350208 := by
  change iterate 1048576 c0 (348160+2048) = _
  rw [iterate_add,r348160]
  exact b350208
private theorem r352256 : iterate 1048576 c0 352256 = c352256 := by
  change iterate 1048576 c0 (350208+2048) = _
  rw [iterate_add,r350208]
  exact b352256
private theorem r354304 : iterate 1048576 c0 354304 = c354304 := by
  change iterate 1048576 c0 (352256+2048) = _
  rw [iterate_add,r352256]
  exact b354304
private theorem r356352 : iterate 1048576 c0 356352 = c356352 := by
  change iterate 1048576 c0 (354304+2048) = _
  rw [iterate_add,r354304]
  exact b356352
private theorem r358400 : iterate 1048576 c0 358400 = c358400 := by
  change iterate 1048576 c0 (356352+2048) = _
  rw [iterate_add,r356352]
  exact b358400
private theorem r360448 : iterate 1048576 c0 360448 = c360448 := by
  change iterate 1048576 c0 (358400+2048) = _
  rw [iterate_add,r358400]
  exact b360448
private theorem r362496 : iterate 1048576 c0 362496 = c362496 := by
  change iterate 1048576 c0 (360448+2048) = _
  rw [iterate_add,r360448]
  exact b362496
private theorem r364544 : iterate 1048576 c0 364544 = c364544 := by
  change iterate 1048576 c0 (362496+2048) = _
  rw [iterate_add,r362496]
  exact b364544
private theorem r366592 : iterate 1048576 c0 366592 = c366592 := by
  change iterate 1048576 c0 (364544+2048) = _
  rw [iterate_add,r364544]
  exact b366592
private theorem r368640 : iterate 1048576 c0 368640 = c368640 := by
  change iterate 1048576 c0 (366592+2048) = _
  rw [iterate_add,r366592]
  exact b368640
private theorem r370688 : iterate 1048576 c0 370688 = c370688 := by
  change iterate 1048576 c0 (368640+2048) = _
  rw [iterate_add,r368640]
  exact b370688
private theorem r372736 : iterate 1048576 c0 372736 = c372736 := by
  change iterate 1048576 c0 (370688+2048) = _
  rw [iterate_add,r370688]
  exact b372736
private theorem r374784 : iterate 1048576 c0 374784 = c374784 := by
  change iterate 1048576 c0 (372736+2048) = _
  rw [iterate_add,r372736]
  exact b374784
private theorem r376832 : iterate 1048576 c0 376832 = c376832 := by
  change iterate 1048576 c0 (374784+2048) = _
  rw [iterate_add,r374784]
  exact b376832
private theorem r378880 : iterate 1048576 c0 378880 = c378880 := by
  change iterate 1048576 c0 (376832+2048) = _
  rw [iterate_add,r376832]
  exact b378880
private theorem r380928 : iterate 1048576 c0 380928 = c380928 := by
  change iterate 1048576 c0 (378880+2048) = _
  rw [iterate_add,r378880]
  exact b380928
private theorem r382976 : iterate 1048576 c0 382976 = c382976 := by
  change iterate 1048576 c0 (380928+2048) = _
  rw [iterate_add,r380928]
  exact b382976
private theorem r385024 : iterate 1048576 c0 385024 = c385024 := by
  change iterate 1048576 c0 (382976+2048) = _
  rw [iterate_add,r382976]
  exact b385024
private theorem r387072 : iterate 1048576 c0 387072 = c387072 := by
  change iterate 1048576 c0 (385024+2048) = _
  rw [iterate_add,r385024]
  exact b387072
private theorem r389120 : iterate 1048576 c0 389120 = c389120 := by
  change iterate 1048576 c0 (387072+2048) = _
  rw [iterate_add,r387072]
  exact b389120
private theorem r391168 : iterate 1048576 c0 391168 = c391168 := by
  change iterate 1048576 c0 (389120+2048) = _
  rw [iterate_add,r389120]
  exact b391168
private theorem r393216 : iterate 1048576 c0 393216 = c393216 := by
  change iterate 1048576 c0 (391168+2048) = _
  rw [iterate_add,r391168]
  exact b393216
private theorem r395264 : iterate 1048576 c0 395264 = c395264 := by
  change iterate 1048576 c0 (393216+2048) = _
  rw [iterate_add,r393216]
  exact b395264
private theorem r397312 : iterate 1048576 c0 397312 = c397312 := by
  change iterate 1048576 c0 (395264+2048) = _
  rw [iterate_add,r395264]
  exact b397312
private theorem r399360 : iterate 1048576 c0 399360 = c399360 := by
  change iterate 1048576 c0 (397312+2048) = _
  rw [iterate_add,r397312]
  exact b399360
private theorem r401408 : iterate 1048576 c0 401408 = c401408 := by
  change iterate 1048576 c0 (399360+2048) = _
  rw [iterate_add,r399360]
  exact b401408
private theorem r403456 : iterate 1048576 c0 403456 = c403456 := by
  change iterate 1048576 c0 (401408+2048) = _
  rw [iterate_add,r401408]
  exact b403456
private theorem r405504 : iterate 1048576 c0 405504 = c405504 := by
  change iterate 1048576 c0 (403456+2048) = _
  rw [iterate_add,r403456]
  exact b405504
private theorem r407552 : iterate 1048576 c0 407552 = c407552 := by
  change iterate 1048576 c0 (405504+2048) = _
  rw [iterate_add,r405504]
  exact b407552
private theorem r409600 : iterate 1048576 c0 409600 = c409600 := by
  change iterate 1048576 c0 (407552+2048) = _
  rw [iterate_add,r407552]
  exact b409600
private theorem r411648 : iterate 1048576 c0 411648 = c411648 := by
  change iterate 1048576 c0 (409600+2048) = _
  rw [iterate_add,r409600]
  exact b411648
private theorem r413696 : iterate 1048576 c0 413696 = c413696 := by
  change iterate 1048576 c0 (411648+2048) = _
  rw [iterate_add,r411648]
  exact b413696
private theorem r415744 : iterate 1048576 c0 415744 = c415744 := by
  change iterate 1048576 c0 (413696+2048) = _
  rw [iterate_add,r413696]
  exact b415744
private theorem r417792 : iterate 1048576 c0 417792 = c417792 := by
  change iterate 1048576 c0 (415744+2048) = _
  rw [iterate_add,r415744]
  exact b417792
private theorem r419840 : iterate 1048576 c0 419840 = c419840 := by
  change iterate 1048576 c0 (417792+2048) = _
  rw [iterate_add,r417792]
  exact b419840
private theorem r421888 : iterate 1048576 c0 421888 = c421888 := by
  change iterate 1048576 c0 (419840+2048) = _
  rw [iterate_add,r419840]
  exact b421888
private theorem r423936 : iterate 1048576 c0 423936 = c423936 := by
  change iterate 1048576 c0 (421888+2048) = _
  rw [iterate_add,r421888]
  exact b423936
private theorem r425984 : iterate 1048576 c0 425984 = c425984 := by
  change iterate 1048576 c0 (423936+2048) = _
  rw [iterate_add,r423936]
  exact b425984
private theorem r428032 : iterate 1048576 c0 428032 = c428032 := by
  change iterate 1048576 c0 (425984+2048) = _
  rw [iterate_add,r425984]
  exact b428032
private theorem r430080 : iterate 1048576 c0 430080 = c430080 := by
  change iterate 1048576 c0 (428032+2048) = _
  rw [iterate_add,r428032]
  exact b430080
private theorem r432128 : iterate 1048576 c0 432128 = c432128 := by
  change iterate 1048576 c0 (430080+2048) = _
  rw [iterate_add,r430080]
  exact b432128
private theorem r434176 : iterate 1048576 c0 434176 = c434176 := by
  change iterate 1048576 c0 (432128+2048) = _
  rw [iterate_add,r432128]
  exact b434176
private theorem r436224 : iterate 1048576 c0 436224 = c436224 := by
  change iterate 1048576 c0 (434176+2048) = _
  rw [iterate_add,r434176]
  exact b436224
private theorem r438272 : iterate 1048576 c0 438272 = c438272 := by
  change iterate 1048576 c0 (436224+2048) = _
  rw [iterate_add,r436224]
  exact b438272
private theorem r440320 : iterate 1048576 c0 440320 = c440320 := by
  change iterate 1048576 c0 (438272+2048) = _
  rw [iterate_add,r438272]
  exact b440320
private theorem r442368 : iterate 1048576 c0 442368 = c442368 := by
  change iterate 1048576 c0 (440320+2048) = _
  rw [iterate_add,r440320]
  exact b442368
private theorem r444416 : iterate 1048576 c0 444416 = c444416 := by
  change iterate 1048576 c0 (442368+2048) = _
  rw [iterate_add,r442368]
  exact b444416
private theorem r446464 : iterate 1048576 c0 446464 = c446464 := by
  change iterate 1048576 c0 (444416+2048) = _
  rw [iterate_add,r444416]
  exact b446464
private theorem r448512 : iterate 1048576 c0 448512 = c448512 := by
  change iterate 1048576 c0 (446464+2048) = _
  rw [iterate_add,r446464]
  exact b448512
private theorem r450560 : iterate 1048576 c0 450560 = c450560 := by
  change iterate 1048576 c0 (448512+2048) = _
  rw [iterate_add,r448512]
  exact b450560
private theorem r452608 : iterate 1048576 c0 452608 = c452608 := by
  change iterate 1048576 c0 (450560+2048) = _
  rw [iterate_add,r450560]
  exact b452608
private theorem r454656 : iterate 1048576 c0 454656 = c454656 := by
  change iterate 1048576 c0 (452608+2048) = _
  rw [iterate_add,r452608]
  exact b454656
private theorem r456704 : iterate 1048576 c0 456704 = c456704 := by
  change iterate 1048576 c0 (454656+2048) = _
  rw [iterate_add,r454656]
  exact b456704
private theorem r458752 : iterate 1048576 c0 458752 = c458752 := by
  change iterate 1048576 c0 (456704+2048) = _
  rw [iterate_add,r456704]
  exact b458752
private theorem r460800 : iterate 1048576 c0 460800 = c460800 := by
  change iterate 1048576 c0 (458752+2048) = _
  rw [iterate_add,r458752]
  exact b460800
private theorem r462848 : iterate 1048576 c0 462848 = c462848 := by
  change iterate 1048576 c0 (460800+2048) = _
  rw [iterate_add,r460800]
  exact b462848
private theorem r464896 : iterate 1048576 c0 464896 = c464896 := by
  change iterate 1048576 c0 (462848+2048) = _
  rw [iterate_add,r462848]
  exact b464896
private theorem r466944 : iterate 1048576 c0 466944 = c466944 := by
  change iterate 1048576 c0 (464896+2048) = _
  rw [iterate_add,r464896]
  exact b466944
private theorem r468992 : iterate 1048576 c0 468992 = c468992 := by
  change iterate 1048576 c0 (466944+2048) = _
  rw [iterate_add,r466944]
  exact b468992
private theorem r471040 : iterate 1048576 c0 471040 = c471040 := by
  change iterate 1048576 c0 (468992+2048) = _
  rw [iterate_add,r468992]
  exact b471040
private theorem r473088 : iterate 1048576 c0 473088 = c473088 := by
  change iterate 1048576 c0 (471040+2048) = _
  rw [iterate_add,r471040]
  exact b473088
private theorem r475136 : iterate 1048576 c0 475136 = c475136 := by
  change iterate 1048576 c0 (473088+2048) = _
  rw [iterate_add,r473088]
  exact b475136
private theorem r477184 : iterate 1048576 c0 477184 = c477184 := by
  change iterate 1048576 c0 (475136+2048) = _
  rw [iterate_add,r475136]
  exact b477184
private theorem r479232 : iterate 1048576 c0 479232 = c479232 := by
  change iterate 1048576 c0 (477184+2048) = _
  rw [iterate_add,r477184]
  exact b479232
private theorem r481280 : iterate 1048576 c0 481280 = c481280 := by
  change iterate 1048576 c0 (479232+2048) = _
  rw [iterate_add,r479232]
  exact b481280
private theorem r483328 : iterate 1048576 c0 483328 = c483328 := by
  change iterate 1048576 c0 (481280+2048) = _
  rw [iterate_add,r481280]
  exact b483328
private theorem r485376 : iterate 1048576 c0 485376 = c485376 := by
  change iterate 1048576 c0 (483328+2048) = _
  rw [iterate_add,r483328]
  exact b485376
private theorem r487424 : iterate 1048576 c0 487424 = c487424 := by
  change iterate 1048576 c0 (485376+2048) = _
  rw [iterate_add,r485376]
  exact b487424
private theorem r489472 : iterate 1048576 c0 489472 = c489472 := by
  change iterate 1048576 c0 (487424+2048) = _
  rw [iterate_add,r487424]
  exact b489472
private theorem r491520 : iterate 1048576 c0 491520 = c491520 := by
  change iterate 1048576 c0 (489472+2048) = _
  rw [iterate_add,r489472]
  exact b491520
private theorem r493568 : iterate 1048576 c0 493568 = c493568 := by
  change iterate 1048576 c0 (491520+2048) = _
  rw [iterate_add,r491520]
  exact b493568
private theorem r495616 : iterate 1048576 c0 495616 = c495616 := by
  change iterate 1048576 c0 (493568+2048) = _
  rw [iterate_add,r493568]
  exact b495616
private theorem r497664 : iterate 1048576 c0 497664 = c497664 := by
  change iterate 1048576 c0 (495616+2048) = _
  rw [iterate_add,r495616]
  exact b497664
private theorem r499712 : iterate 1048576 c0 499712 = c499712 := by
  change iterate 1048576 c0 (497664+2048) = _
  rw [iterate_add,r497664]
  exact b499712
private theorem r501760 : iterate 1048576 c0 501760 = c501760 := by
  change iterate 1048576 c0 (499712+2048) = _
  rw [iterate_add,r499712]
  exact b501760
private theorem r503808 : iterate 1048576 c0 503808 = c503808 := by
  change iterate 1048576 c0 (501760+2048) = _
  rw [iterate_add,r501760]
  exact b503808
private theorem r505856 : iterate 1048576 c0 505856 = c505856 := by
  change iterate 1048576 c0 (503808+2048) = _
  rw [iterate_add,r503808]
  exact b505856
private theorem r507904 : iterate 1048576 c0 507904 = c507904 := by
  change iterate 1048576 c0 (505856+2048) = _
  rw [iterate_add,r505856]
  exact b507904
private theorem r509952 : iterate 1048576 c0 509952 = c509952 := by
  change iterate 1048576 c0 (507904+2048) = _
  rw [iterate_add,r507904]
  exact b509952
private theorem r512000 : iterate 1048576 c0 512000 = c512000 := by
  change iterate 1048576 c0 (509952+2048) = _
  rw [iterate_add,r509952]
  exact b512000
private theorem r514048 : iterate 1048576 c0 514048 = c514048 := by
  change iterate 1048576 c0 (512000+2048) = _
  rw [iterate_add,r512000]
  exact b514048
private theorem r516096 : iterate 1048576 c0 516096 = c516096 := by
  change iterate 1048576 c0 (514048+2048) = _
  rw [iterate_add,r514048]
  exact b516096
private theorem r518144 : iterate 1048576 c0 518144 = c518144 := by
  change iterate 1048576 c0 (516096+2048) = _
  rw [iterate_add,r516096]
  exact b518144
private theorem r520192 : iterate 1048576 c0 520192 = c520192 := by
  change iterate 1048576 c0 (518144+2048) = _
  rw [iterate_add,r518144]
  exact b520192
private theorem r522240 : iterate 1048576 c0 522240 = c522240 := by
  change iterate 1048576 c0 (520192+2048) = _
  rw [iterate_add,r520192]
  exact b522240
private theorem r524288 : iterate 1048576 c0 524288 = c524288 := by
  change iterate 1048576 c0 (522240+2048) = _
  rw [iterate_add,r522240]
  exact b524288
private theorem r526336 : iterate 1048576 c0 526336 = c526336 := by
  change iterate 1048576 c0 (524288+2048) = _
  rw [iterate_add,r524288]
  exact b526336
private theorem r528384 : iterate 1048576 c0 528384 = c528384 := by
  change iterate 1048576 c0 (526336+2048) = _
  rw [iterate_add,r526336]
  exact b528384
private theorem r530432 : iterate 1048576 c0 530432 = c530432 := by
  change iterate 1048576 c0 (528384+2048) = _
  rw [iterate_add,r528384]
  exact b530432
private theorem r532480 : iterate 1048576 c0 532480 = c532480 := by
  change iterate 1048576 c0 (530432+2048) = _
  rw [iterate_add,r530432]
  exact b532480
private theorem r534528 : iterate 1048576 c0 534528 = c534528 := by
  change iterate 1048576 c0 (532480+2048) = _
  rw [iterate_add,r532480]
  exact b534528
private theorem r536576 : iterate 1048576 c0 536576 = c536576 := by
  change iterate 1048576 c0 (534528+2048) = _
  rw [iterate_add,r534528]
  exact b536576
private theorem r538624 : iterate 1048576 c0 538624 = c538624 := by
  change iterate 1048576 c0 (536576+2048) = _
  rw [iterate_add,r536576]
  exact b538624
private theorem r540672 : iterate 1048576 c0 540672 = c540672 := by
  change iterate 1048576 c0 (538624+2048) = _
  rw [iterate_add,r538624]
  exact b540672
private theorem r542720 : iterate 1048576 c0 542720 = c542720 := by
  change iterate 1048576 c0 (540672+2048) = _
  rw [iterate_add,r540672]
  exact b542720
private theorem r544768 : iterate 1048576 c0 544768 = c544768 := by
  change iterate 1048576 c0 (542720+2048) = _
  rw [iterate_add,r542720]
  exact b544768
private theorem r546816 : iterate 1048576 c0 546816 = c546816 := by
  change iterate 1048576 c0 (544768+2048) = _
  rw [iterate_add,r544768]
  exact b546816
private theorem r548864 : iterate 1048576 c0 548864 = c548864 := by
  change iterate 1048576 c0 (546816+2048) = _
  rw [iterate_add,r546816]
  exact b548864
private theorem r550912 : iterate 1048576 c0 550912 = c550912 := by
  change iterate 1048576 c0 (548864+2048) = _
  rw [iterate_add,r548864]
  exact b550912
private theorem r552960 : iterate 1048576 c0 552960 = c552960 := by
  change iterate 1048576 c0 (550912+2048) = _
  rw [iterate_add,r550912]
  exact b552960
private theorem r555008 : iterate 1048576 c0 555008 = c555008 := by
  change iterate 1048576 c0 (552960+2048) = _
  rw [iterate_add,r552960]
  exact b555008
private theorem r557056 : iterate 1048576 c0 557056 = c557056 := by
  change iterate 1048576 c0 (555008+2048) = _
  rw [iterate_add,r555008]
  exact b557056
private theorem r559104 : iterate 1048576 c0 559104 = c559104 := by
  change iterate 1048576 c0 (557056+2048) = _
  rw [iterate_add,r557056]
  exact b559104
private theorem r561152 : iterate 1048576 c0 561152 = c561152 := by
  change iterate 1048576 c0 (559104+2048) = _
  rw [iterate_add,r559104]
  exact b561152
private theorem r563200 : iterate 1048576 c0 563200 = c563200 := by
  change iterate 1048576 c0 (561152+2048) = _
  rw [iterate_add,r561152]
  exact b563200
private theorem r565248 : iterate 1048576 c0 565248 = c565248 := by
  change iterate 1048576 c0 (563200+2048) = _
  rw [iterate_add,r563200]
  exact b565248
private theorem r567296 : iterate 1048576 c0 567296 = c567296 := by
  change iterate 1048576 c0 (565248+2048) = _
  rw [iterate_add,r565248]
  exact b567296
private theorem r569344 : iterate 1048576 c0 569344 = c569344 := by
  change iterate 1048576 c0 (567296+2048) = _
  rw [iterate_add,r567296]
  exact b569344
private theorem r571392 : iterate 1048576 c0 571392 = c571392 := by
  change iterate 1048576 c0 (569344+2048) = _
  rw [iterate_add,r569344]
  exact b571392
private theorem r573440 : iterate 1048576 c0 573440 = c573440 := by
  change iterate 1048576 c0 (571392+2048) = _
  rw [iterate_add,r571392]
  exact b573440
private theorem r575488 : iterate 1048576 c0 575488 = c575488 := by
  change iterate 1048576 c0 (573440+2048) = _
  rw [iterate_add,r573440]
  exact b575488
private theorem r577536 : iterate 1048576 c0 577536 = c577536 := by
  change iterate 1048576 c0 (575488+2048) = _
  rw [iterate_add,r575488]
  exact b577536
private theorem r579584 : iterate 1048576 c0 579584 = c579584 := by
  change iterate 1048576 c0 (577536+2048) = _
  rw [iterate_add,r577536]
  exact b579584
private theorem r581632 : iterate 1048576 c0 581632 = c581632 := by
  change iterate 1048576 c0 (579584+2048) = _
  rw [iterate_add,r579584]
  exact b581632
private theorem r583680 : iterate 1048576 c0 583680 = c583680 := by
  change iterate 1048576 c0 (581632+2048) = _
  rw [iterate_add,r581632]
  exact b583680
private theorem r585728 : iterate 1048576 c0 585728 = c585728 := by
  change iterate 1048576 c0 (583680+2048) = _
  rw [iterate_add,r583680]
  exact b585728
private theorem r587776 : iterate 1048576 c0 587776 = c587776 := by
  change iterate 1048576 c0 (585728+2048) = _
  rw [iterate_add,r585728]
  exact b587776
private theorem r589824 : iterate 1048576 c0 589824 = c589824 := by
  change iterate 1048576 c0 (587776+2048) = _
  rw [iterate_add,r587776]
  exact b589824
private theorem r591872 : iterate 1048576 c0 591872 = c591872 := by
  change iterate 1048576 c0 (589824+2048) = _
  rw [iterate_add,r589824]
  exact b591872
private theorem r593920 : iterate 1048576 c0 593920 = c593920 := by
  change iterate 1048576 c0 (591872+2048) = _
  rw [iterate_add,r591872]
  exact b593920
private theorem r595968 : iterate 1048576 c0 595968 = c595968 := by
  change iterate 1048576 c0 (593920+2048) = _
  rw [iterate_add,r593920]
  exact b595968
private theorem r598016 : iterate 1048576 c0 598016 = c598016 := by
  change iterate 1048576 c0 (595968+2048) = _
  rw [iterate_add,r595968]
  exact b598016
private theorem r600064 : iterate 1048576 c0 600064 = c600064 := by
  change iterate 1048576 c0 (598016+2048) = _
  rw [iterate_add,r598016]
  exact b600064
private theorem r602112 : iterate 1048576 c0 602112 = c602112 := by
  change iterate 1048576 c0 (600064+2048) = _
  rw [iterate_add,r600064]
  exact b602112
private theorem r604160 : iterate 1048576 c0 604160 = c604160 := by
  change iterate 1048576 c0 (602112+2048) = _
  rw [iterate_add,r602112]
  exact b604160
private theorem r606208 : iterate 1048576 c0 606208 = c606208 := by
  change iterate 1048576 c0 (604160+2048) = _
  rw [iterate_add,r604160]
  exact b606208
private theorem r608256 : iterate 1048576 c0 608256 = c608256 := by
  change iterate 1048576 c0 (606208+2048) = _
  rw [iterate_add,r606208]
  exact b608256
private theorem r610304 : iterate 1048576 c0 610304 = c610304 := by
  change iterate 1048576 c0 (608256+2048) = _
  rw [iterate_add,r608256]
  exact b610304
private theorem r612352 : iterate 1048576 c0 612352 = c612352 := by
  change iterate 1048576 c0 (610304+2048) = _
  rw [iterate_add,r610304]
  exact b612352
private theorem r614400 : iterate 1048576 c0 614400 = c614400 := by
  change iterate 1048576 c0 (612352+2048) = _
  rw [iterate_add,r612352]
  exact b614400
private theorem r616448 : iterate 1048576 c0 616448 = c616448 := by
  change iterate 1048576 c0 (614400+2048) = _
  rw [iterate_add,r614400]
  exact b616448
private theorem r618496 : iterate 1048576 c0 618496 = c618496 := by
  change iterate 1048576 c0 (616448+2048) = _
  rw [iterate_add,r616448]
  exact b618496
private theorem r620544 : iterate 1048576 c0 620544 = c620544 := by
  change iterate 1048576 c0 (618496+2048) = _
  rw [iterate_add,r618496]
  exact b620544
private theorem r622592 : iterate 1048576 c0 622592 = c622592 := by
  change iterate 1048576 c0 (620544+2048) = _
  rw [iterate_add,r620544]
  exact b622592
private theorem r624640 : iterate 1048576 c0 624640 = c624640 := by
  change iterate 1048576 c0 (622592+2048) = _
  rw [iterate_add,r622592]
  exact b624640
private theorem r626688 : iterate 1048576 c0 626688 = c626688 := by
  change iterate 1048576 c0 (624640+2048) = _
  rw [iterate_add,r624640]
  exact b626688
private theorem r628736 : iterate 1048576 c0 628736 = c628736 := by
  change iterate 1048576 c0 (626688+2048) = _
  rw [iterate_add,r626688]
  exact b628736
private theorem r630784 : iterate 1048576 c0 630784 = c630784 := by
  change iterate 1048576 c0 (628736+2048) = _
  rw [iterate_add,r628736]
  exact b630784
private theorem r632832 : iterate 1048576 c0 632832 = c632832 := by
  change iterate 1048576 c0 (630784+2048) = _
  rw [iterate_add,r630784]
  exact b632832
private theorem r634880 : iterate 1048576 c0 634880 = c634880 := by
  change iterate 1048576 c0 (632832+2048) = _
  rw [iterate_add,r632832]
  exact b634880
private theorem r636928 : iterate 1048576 c0 636928 = c636928 := by
  change iterate 1048576 c0 (634880+2048) = _
  rw [iterate_add,r634880]
  exact b636928
private theorem r638975 : iterate 1048576 c0 638975 = c638975 := by
  change iterate 1048576 c0 (636928+2047) = _
  rw [iterate_add,r636928]
  exact b638975
private theorem suffix_matches {w m seed start n c : Nat} (mn : modulus w = m)
    (same : start = seed) (small : seed < modulus w) (run : iterate w seed n = c)
    (bad : ¬ modulus w ∣ c+1) : ¬ m ∣ start^(2^n)+1 := by
  subst m
  subst start
  exact fails_of_run small run bad

theorem result : OMA.R_oeis_a000215_R2_H1_R1_H1_R1.H2 := by
  have mod_value : modulus 1048576 = 2^(2^20)+1 := by
    simp only [modulus, Nat.shiftLeft_eq, one_mul, show (2:Nat)^20 = 1048576 by decide]
  unfold OMA.R_oeis_a000215_R2_H1_R1_H1_R1.H2
  exact suffix_matches (w:=1048576) (seed:=c0) (n:=638975) (c:=c638975) mod_value
    (by decide +kernel) (by decide +kernel) r638975 (by decide +kernel)
end FermatFold

theorem OMA.solution : OMA.R_oeis_a000215_R2_H1_R1_H1_R1.H2 := FermatFold.result
