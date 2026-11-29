import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer

/-! Mersenne primes forced by the abundance of a closed prime-successor forest.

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


/-- Disjoint closed forests cannot both occupy the same abundance window. -/
theorem disjoint_windows {P Q : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) (dis : Disjoint P Q)
    (forests : ∀ S ∈ [P,Q],
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧
      (∀ p ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ S) ∧
      (∀ p ∈ S, ∀ r ∈ S, ∀ c ∈ S, c ∣ p+1 → c ∣ r+1 → p = r))
    (mass : ∀ S ∈ [P,Q],
      (2*(2:ℚ)^k)/(2*2^k-1) < ∏ p ∈ S, (1+1/(p:ℚ)) ∧
      (∏ p ∈ S, (1+1/(p:ℚ))) < (2:ℚ)^k/(2^k-1)) : False := by
  have source (S : Finset ℕ) (hs : S ∈ [P,Q]) := by
    exact mersenne_window hk (forests S hs).1 (forests S hs).2.1 (forests S hs).2.2
      (mass S hs).1 (mass S hs).2
  obtain ⟨b,hb,hB,⟨u,hu⟩,hp⟩ := source P (by simp)
  obtain ⟨c,hc,hC,⟨v,hv⟩,hq⟩ := source Q (by simp)
  have eq : b = c := by omega
  exact Finset.disjoint_left.mp dis hp (eq ▸ hq)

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

/-- The two factors just below powers of two in the Aurifeuillean factorization of 2^(6q)+1
lie in the same normalized abundance window. Here x = 2^((q-1)/2) when q is odd. -/
theorem aurifeuillean_windows {x : ℚ} (hx : 4 ≤ x) :
    let A := 2*x^2/(2*x^2-2*x+1)
    let B := 4*x^4/(4*x^4-4*x^3+2*x^2-2*x+1)
    2*x/(2*x-1) < A ∧ A < x/(x-1) ∧ 2*x/(2*x-1) < B ∧ B < x/(x-1) := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hx
  dsimp only
  have den2 : 0 < 2*(4+t)^2-2*(4+t)+1 := by ring_nf; positivity
  have den4 : 0 < 4*(4+t)^4-4*(4+t)^3+2*(4+t)^2-2*(4+t)+1 := by ring_nf; positivity
  refine ⟨(div_lt_div_iff₀ (by linarith) den2).mpr ?_, (div_lt_div_iff₀ den2 (by linarith)).mpr ?_,
    (div_lt_div_iff₀ (by linarith) den4).mpr ?_, (div_lt_div_iff₀ den4 (by linarith)).mpr ?_⟩ <;>
    apply sub_pos.mp <;> ring_nf <;> positivity

end UnitaryPerfectMersenneWindow
