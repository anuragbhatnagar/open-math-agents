import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact counting of large-prime obstructions in an arithmetic progression
for the divisibility problem of Erdős #396. -/

namespace Erdos396LargePrime

open Finset

/-- The square-root cutoff is strict. Every divisor above it is missing
from the central binomial coefficient if it belongs to a low shift. -/
theorem above_square_root_obstructs (n i p : ℕ) (hp : p.Prime) (hi : i ≤ n)
    (small : 2*i < p) (top : 2*n < p^2) (row : p ∣ n-i) :
    ¬ p ∣ n.centralBinom := by
  have li : Nat.log p (n+n) < 2 := Nat.log_lt_of_lt_pow' (by decide) (by omega)
  obtain ⟨q,hq⟩ := row
  have en : n=i+p*q := by omega
  have e1 : n%p=i := by
    rw [en,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have f : ((Ico 1 2).filter fun j => p^j≤n%p^j+n%p^j) = ∅ := by
    ext j
    simp only [mem_filter, mem_Ico, notMem_empty, iff_false]
    rintro ⟨⟨hj₁,hj₂⟩, hit⟩
    obtain rfl : j=1 := by omega
    rw [pow_one,e1] at hit; omega
  intro yes
  have v := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp yes
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp li,f,card_empty] at v
  omega

end Erdos396LargePrime

namespace Erdos396LargePrime

open Finset

/-- The canonical index for which the progression hits (i) modulo (p). -/
noncomputable def hitIndex (a M i p : ℕ) : ℕ :=
  (((i : ZMod p) - a) * (M : ZMod p)⁻¹).val

private theorem hit_iff_residue (a M i p t : ℕ) (hp : p.Prime)
    (hi : i≤a) (cop : ¬p ∣ M) :
    p ∣ a+M*t-i ↔ t%p=hitIndex a M i p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have m0 : (M : ZMod p) ≠ 0 := fun h => cop ((ZMod.natCast_eq_zero_iff M p).mp h)
  rw [← Nat.modEq_iff_dvd' (show i≤a+M*t by omega), ← ZMod.natCast_eq_natCast_iff]
  push_cast
  have he : (↑t : ZMod p) = (↑i - ↑a) * (↑M : ZMod p)⁻¹ ↔
      t % p = hitIndex a M i p := by
    rw [hitIndex, ← ZMod.val_natCast]
    exact ⟨congrArg ZMod.val, fun h => by simpa using congrArg (fun x : ℕ => (x : ZMod p)) h⟩
  rw [← he]
  constructor
  · intro h
    have hm : (M : ZMod p)*(t : ZMod p)=i-a := eq_sub_of_add_eq (by simpa [add_comm] using h.symm)
    rw [← hm]
    field_simp
  · intro h
    rw [h, show (M : ZMod p)*((i-a)*(M : ZMod p)⁻¹)=i-a by field_simp]
    ring

private theorem residue_filter_card (T p r : ℕ) (hp : 0<p) (hr : r<p) :
    ((range T).filter (fun t => t%p=r)).card = (T+p-1-r)/p := by
  let L := (T+p-1-r)/p
  have span (j : ℕ) : j<L ↔ r+p*j<T := by
    change j < (T+p-1-r)/p ↔ r+p*j<T
    rw [Nat.lt_div_iff_mul_lt hp,Nat.mul_comm j p]
    omega
  let inject : ℕ ↪ ℕ := ⟨fun j => r+p*j, fun x y h =>
    Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)⟩
  have sets : (range L).map inject = (range T).filter (fun t => t%p=r) := by
    ext t
    simp only [mem_map, mem_range, mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change r+p*j<T ∧ (r+p*j)%p=r
      exact ⟨(span j).mp hj,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
    · rintro ⟨ht,eq⟩
      have ti : r+p*(t/p)=t := by rw [← eq, Nat.mod_add_div]
      exact ⟨t/p,(span _).mpr (by simpa only [ti] using ht),ti⟩
  rw [← sets,card_map,card_range]

/-- Number of indices in the prefix whose shifted term is below (p^2/2). -/
def cutoff (a M i T p : ℕ) : ℕ :=
  min T ((p^2+2*M-1-2*(a-i))/(2*M))

private theorem cutoff_iff (a M i T p t : ℕ) (pos : 0<M) (hi : i≤a) :
    t<cutoff a M i T p ↔ t<T ∧ 2*(a+M*t-i)<p^2 := by
  rw [cutoff,lt_min_iff,Nat.lt_div_iff_mul_lt (by omega : 0<2*M)]
  have sub : a+M*t-i=(a-i)+M*t := by omega
  rw [sub, Nat.mul_add, show t*(2*M)=2*(M*t) by ring]
  omega

private theorem obstruction_on_row (n i p : ℕ) (hp : p.Prime) (hi : i≤n)
    (small : 2*i<p) (row : p ∣ n-i) (square : 2*(n-i)<p^2) :
    ¬p ∣ n.centralBinom := by
  obtain ⟨q,hq⟩ := row
  have below : p*(2*q)<p*p := by rwa [hq,pow_two,show 2*(p*q)=p*(2*q) by ring] at square
  have quot := (Nat.mul_lt_mul_left hp.pos).mp below
  have b := Nat.mul_le_mul_left p (show 2*q+1≤p by omega)
  rw [Nat.mul_add,Nat.mul_one,← pow_two,show p*(2*q)=2*(p*q) by ring] at b
  apply above_square_root_obstructs n i p hp hi small _ (hq ▸ dvd_mul_right p q)
  omega

/-- Exact number of terms in a prefix that fail a fixed row because of a
prime in (S) exceeding the square-root cutoff for that particular term.
Distinct primes cannot both account for the same failure. -/
theorem count_above_square_root (a M i T : ℕ) (S : Finset ℕ)
    (start : i<a) (pos : 0<M)
    (candidate : ∀ p ∈ S, p.Prime ∧ ¬p ∣ M ∧ 2*i<p) :
    ((range T).filter (fun t => ∃ p ∈ S, 2*(a+M*t-i)<p^2 ∧
      p ∣ a+M*t-i ∧ ¬p ∣ (a+M*t).centralBinom)).card =
      ∑ p ∈ S, (cutoff a M i T p+p-1-hitIndex a M i p)/p := by
  classical
  let hit (p : ℕ) := (range (cutoff a M i T p)).filter (fun t => p ∣ a+M*t-i)
  have same :
      (range T).filter (fun t => ∃ p ∈ S, 2*(a+M*t-i)<p^2 ∧
        p ∣ a+M*t-i ∧ ¬p ∣ (a+M*t).centralBinom) = S.biUnion hit := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,p,hp,top,div,_⟩ := mem_filter.mp h
      have short := (cutoff_iff a M i T p t pos start.le).mpr ⟨mem_range.mp ht,top⟩
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr short,div⟩⟩
    · intro h
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
      obtain ⟨ht,div⟩ := mem_filter.mp h
      obtain ⟨ht,top⟩ := (cutoff_iff a M i T p t pos start.le).mp (mem_range.mp ht)
      have le : i≤a+M*t := by omega
      obtain ⟨prime,_,small⟩ := candidate p hp
      exact mem_filter.mpr ⟨mem_range.mpr ht,p,hp,top,div,
        obstruction_on_row _ _ _ prime le small div top⟩
  have dis : (S : Set ℕ).PairwiseDisjoint hit := by
    intro p hp q hq neq
    apply disjoint_left.mpr
    intro t tp tq
    obtain ⟨tr,pd⟩ := mem_filter.mp tp
    obtain ⟨ts,qd⟩ := mem_filter.mp tq
    have pt := ((cutoff_iff a M i T p t pos start.le).mp (mem_range.mp tr)).2
    have qt := ((cutoff_iff a M i T q t pos start.le).mp (mem_range.mp ts)).2
    have cop := (Nat.coprime_primes (candidate p hp).1 (candidate q hq).1).mpr neq
    have pq := Nat.le_of_dvd (show 0<a+M*t-i by omega) (cop.mul_dvd_of_dvd_of_dvd pd qd)
    rcases le_total p q with order|order
    · have sq := Nat.mul_le_mul_left p order
      nlinarith only [pq, pt, sq]
    · have sq := Nat.mul_le_mul_right q order
      nlinarith only [pq, qt, sq]
  rw [same,card_biUnion dis]
  apply sum_congr rfl
  intro p hp
  obtain ⟨prime,cop,_⟩ := candidate p hp
  have sets : hit p = (range (cutoff a M i T p)).filter (fun t => t%p=hitIndex a M i p) := by
    ext t
    simp only [hit,mem_filter,hit_iff_residue a M i p t prime start.le cop]
  let _ : NeZero p := ⟨prime.ne_zero⟩
  rw [sets]
  exact residue_filter_card _ p (hitIndex a M i p) prime.pos (ZMod.val_lt _)

/-- Every counted failure in row (i) excludes the full window of length
(k+1) for any (k) containing that row. -/
theorem full_window_failure_lower_bound (a M i k T : ℕ) (S : Finset ℕ)
    (start : i<a) (pos : 0<M) (ik : i≤k)
    (candidate : ∀ p ∈ S, p.Prime ∧ ¬p ∣ M ∧ 2*i<p) :
    (∑ p ∈ S, (cutoff a M i T p+p-1-hitIndex a M i p)/p) ≤
      ((range T).filter (fun t =>
        ¬ (a+M*t).descFactorial (k+1) ∣ (a+M*t).centralBinom)).card := by
  classical
  rw [← count_above_square_root a M i T S start pos candidate]
  apply card_le_card
  intro t counted
  obtain ⟨ht,p,_,_,row,miss⟩ := mem_filter.mp counted
  refine mem_filter.mpr ⟨ht,?_⟩
  intro all
  apply miss
  have term : a+M*t-i ∣ (a+M*t).descFactorial (k+1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le ik))
  exact row.trans (term.trans all)

end Erdos396LargePrime
