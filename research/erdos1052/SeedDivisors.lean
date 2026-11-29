import VariableCoreLimit
import BoundedValuation

/-! Consequences of the varying-core cutoff for divisors of the binary seed.
The fixed-257 question in @tctx's notes 296863 and 299387 motivates
the 8*l specialization. The window argument applies to all binary
exponents. It builds on the supplier-count approach, including @kaleidoKurt's
distinct-donor criterion (note 296873) and the fixed-balance counting
argument in reduction R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R4.

To replay using the pinned project, compile the R2 and R3 reductions as
OMAReductions.R_Erdos1052_erdos_1052_R2 and OMAReductions.R_Erdos1052_erdos_1052_R3.
Compile proofs/Erdos1052.erdos_1052.R3.H1.lean as BoundedValuation, then
FixedCoreShell, VariableCoreLimit and this file on the same LEAN_PATH. -/

namespace Erdos1052Seed
open Finset Erdos1052Shell
open scoped ArithmeticFunction.Omega

/-- Ordinary odd primes of n which do not divide the binary seed. -/
def outsideSeed (n : ℕ) : Finset ℕ :=
  (ordinary n).filter fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1

/-- If r has no prime factor up to T, a prime p ≤ T dividing the seed
at exponent m*r already divides the seed at exponent m. -/
theorem seed_dvd_of_rough {m r T p : ℕ} (hT : 2 ≤ T)
    (rough : ∀ q : ℕ, q.Prime → q ∣ r → T < q)
    (hp : p.Prime) (hodd : p ≠ 2) (hle : p ≤ T)
    (hd : p ∣ 2 ^ (m * r) + 1) : p ∣ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : Odd r := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h => (rough 2 Nat.prime_two h).not_ge hT
  have cop : r.Coprime (p - 1) := by
    by_contra h
    obtain ⟨q,hq,hrq,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hpq
    have := rough q hq hrq
    omega
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dvd)
  let x := (2 : ZMod p) ^ m
  have hx : x ^ r + 1 = 0 := by
    simpa [x, pow_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ordR : (-x) ^ r = 1 := by rw [hr.neg_pow]; linear_combination -hx
  have ordP : (-x) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (pow_ne_zero _ two_ne))
  have heq : -x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one ordR) (orderOf_dvd_of_pow_eq_one ordP))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  linear_combination -heq

/-- In the 257 case the sole possible seed prime below the prime cofactor
is 257 itself. -/
theorem small_seed_prime_eq_257 {p l : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hl : l.Prime) (hlt : p < l) (hd : p ∣ 2 ^ (8*l) + 1) : p = 257 := by
  have rough (q : ℕ) (hq : q.Prime) (hql : q ∣ l) : p < q := by
    rwa [(Nat.prime_dvd_prime_iff_eq hq hl).mp hql]
  have d := seed_dvd_of_rough hp.two_le rough hp h2 le_rfl hd
  exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp d

private theorem finite_small_valuation (T : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ T}.Finite := by
  simpa only [Nat.factorization_def _ Nat.prime_two] using OMA.Helpers.upn1052_main T

/-- Among Mersenne primes only 3 can divide a binary seed. -/
private theorem odd_shift_factor {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (seed : p ∣ 2 ^ a + 1) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p + 1 := by
  by_contra! none
  obtain he := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
    (p := 2) (fun hq hd => by by_contra h; exact none _ hq h hd)
  let e := (p+1).primeFactorsList.length
  change p + 1 = 2^e at he
  have pe : (2^e - 1 : ℕ).Prime := by rwa [← he, Nat.add_sub_cancel]
  have e1 : e ≠ 1 := by rintro eq; rw [eq] at he; have := hp.two_le; omega
  have ep := (Nat.prime_of_pow_sub_one_prime e1 pe).2
  have eo := ep.odd_of_ne_two (by rintro eq; rw [eq] at he; omega)
  have : Fact p.Prime := ⟨hp⟩
  have z : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hpow : (2 : ZMod p)^e = 1 := by
    have h := congrArg (fun v : ℕ => (v : ZMod p)) he
    push_cast at h
    simpa [z] using h.symm
  have ha : (2 : ZMod p)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at h
    linear_combination h
  have eq : ((2 : ZMod p)^a)^e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  rw [ha, eo.neg_pow, one_pow] at eq
  have zd : (2 : ZMod p) = 0 := by linear_combination -eq
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zd)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)

/-- Each donor in S consumes a copy of the odd prime q on the right of
the unitary divisor identity. This includes the donor 2 when 2 divides n. -/
private theorem donor_capacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2) (S : Finset ℕ) (sub : S ⊆ n.primeFactors)
    (dv : ∀ p ∈ S, q ∣ 1 + p ^ n.factorization p) : S.card ≤ n.factorization q := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have d : q ^ S.card ∣ 2 * n := by
    rw [← OMA.Helpers.upn1052_formula n hn]
    exact (by simpa using prod_dvd_prod_of_dvd (s := S) (fun _ => q) f dv :
      q ^ S.card ∣ ∏ p ∈ S, f p).trans (prod_dvd_prod_of_subset _ _ f sub)
  have cop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hodd
  exact (hq.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left _).dvd_of_dvd_mul_left d)

open Erdos1052Variable in
/-- Pointwise finite-window estimate. A small seed prime other than 3
must charge an odd divisor of its shift. A repeated base q can accept at
most v_q(n) charges, and an ordinary q can accept just one. -/
theorem window_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (T : ℕ) :
    ((ordinary n).filter (· ≤ T)).card ≤
      1 + Ω (oddCore n) + 2 * ((outsideSeed n).filter (· ≤ T)).card := by
  classical
  let P := (ordinary n).filter (· ≤ T)
  let X := (outsideSeed n).filter (· ≤ T)
  let S := P \ (X ∪ {3})
  let Q := X ∪ bases n
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have spec (p : ℕ) (h : p ∈ S) :
      ∃ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ∣ p + 1 := by
    obtain ⟨hm,exc⟩ := mem_sdiff.mp h
    obtain ⟨ho,ht⟩ := mem_filter.mp hm
    obtain ⟨hpn,h2,he⟩ := mem_filter.mp ho
    have h3 : p ≠ 3 := fun eq => exc (mem_union_right _ (mem_singleton.mpr eq))
    have seed : p ∣ 2 ^ n.factorization 2 + 1 := by
      by_contra no
      exact exc (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ho,no⟩, ht⟩))
    obtain ⟨q,hq,hq2,hd⟩ := odd_shift_factor (Nat.prime_of_mem_primeFactors hpn) h2 h3 seed
    have shift : q ∣ 1 + p ^ n.factorization p := by simpa [he, Nat.add_comm] using hd
    have cap := donor_capacity hn hq hq2 {p} (by simpa using hpn)
      (by simpa using shift)
    have qmem : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      simpa using (show n.factorization q ≠ 0 by simp at cap; omega)
    refine ⟨q,?_,hq,hq2,hd⟩
    by_cases once : n.factorization q = 1
    · apply mem_union_left
      have nq : ¬ q ∣ 2 ^ n.factorization 2 + 1 := by
        intro qs
        have double := donor_capacity hn hq hq2 {p,2} (by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hpn
          · exact mem_singleton.mp hx ▸ two)
          (by simpa [Nat.add_comm] using And.intro shift qs)
        simp [h2, once] at double
      have le : q ≤ p := by
        have b := Nat.le_of_dvd (Nat.succ_pos p) hd
        have ne : q ≠ p+1 := by
          intro eq
          have ev := (Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two h2
          have od := hq.odd_of_ne_two hq2
          rw [eq] at od
          obtain ⟨i,hi⟩ := ev
          obtain ⟨j,hj⟩ := od
          omega
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨qmem,hq2,once⟩,nq⟩,le.trans ht⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨qmem,hq2,once⟩)
  let f (p : ℕ) := if h : p ∈ S then (spec p h).choose else 0
  have selected {p : ℕ} (h : p ∈ S) :
      f p ∈ Q ∧ (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ p + 1 := by simpa [f,h] using (spec p h).choose_spec
  have qinfo {q : ℕ} (h : q ∈ Q) : q.Prime ∧ q ≠ 2 := by
    rcases mem_union.mp h with hx | hb
    · obtain ⟨hm,h2,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
      exact ⟨Nat.prime_of_mem_primeFactors hm,h2⟩
    · obtain ⟨hm,h2,_⟩ := mem_filter.mp hb
      exact ⟨Nat.prime_of_mem_primeFactors hm,h2⟩
  have charge : S.card ≤ ∑ q ∈ Q, n.factorization q := by
    rw [card_eq_sum_card_fiberwise (fun p hp => (selected hp).1 : ∀ p ∈ S, f p ∈ Q)]
    apply sum_le_sum
    intro q hq
    apply donor_capacity hn (qinfo hq).1 (qinfo hq).2
    · intro p h
      exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1).1
    · intro p h
      obtain ⟨hp,eq⟩ := mem_filter.mp h
      have ho := (mem_filter.mp (mem_sdiff.mp hp).1).1
      have he := (mem_filter.mp ho).2.2
      simpa [eq,he,Nat.add_comm] using (selected hp).2.2.2
  have dis : Disjoint X (bases n) := by
    apply disjoint_left.mpr
    intro q hx hb
    exact (mem_filter.mp hb).2.2 (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.2
  have xsum : ∑ q ∈ X, n.factorization q = X.card := by
    calc
      _ = ∑ _q ∈ X, 1 := sum_congr rfl fun q hx =>
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.2
      _ = _ := by simp
  have bsum : ∑ q ∈ bases n, n.factorization q = Ω (oddCore n) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, oddCore,
      OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart (filter_subset _ _)]
    apply sum_congr rfl
    intro q hq
    unfold bases at hq
    rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart (filter_subset _ _), if_pos hq]
  change S.card ≤ ∑ q ∈ X ∪ bases n, n.factorization q at charge
  rw [sum_union dis, xsum, bsum] at charge
  have c := card_le_card_sdiff_add_card (s := P) (t := X ∪ {3})
  have u := card_union_le X {3}
  change P.card ≤ S.card + (X ∪ {3}).card at c
  simp only [card_singleton] at u
  change P.card ≤ 1 + Ω (oddCore n) + 2 * X.card
  omega

/-- A uniform cutoff without any restriction on the binary exponent's factorization. -/
theorem many_small_outsideSeed (H k : ℕ) :
    ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Ω (oddCore n) ≤ H →
      T ≤ n.factorization 2 → k ≤ ((outsideSeed n).filter (· ≤ T)).card := by
  obtain ⟨t,cut⟩ := Erdos1052Variable.many_small_ordinary_primes H (1 + H + 2*k)
  refine ⟨t+1, ?_⟩
  intro n hn hH ha
  have lower := cut n hn hH (by omega)
  have point := window_count hn (by omega) t
  have mono : ((outsideSeed n).filter (· ≤ t)).card ≤ ((outsideSeed n).filter (· ≤ t+1)).card :=
    card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans (by omega)⟩
  omega

/-- Boundedly many ordinary primes outside the binary seed and bounded
multiplicity in the repeated odd core leave only finitely many numbers. -/
theorem finite_bounded_outsideSeed (H B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Ω (oddCore n) ≤ H ∧
      (outsideSeed n).card ≤ B}.Finite := by
  obtain ⟨T,cut⟩ := many_small_outsideSeed H (B+1)
  apply (finite_small_valuation T).subset
  rintro n ⟨hn,hH,hB⟩
  refine ⟨hn,?_⟩
  by_contra! h
  have lower := cut n hn hH h.le
  have upper := (card_filter_le (s := outsideSeed n) (· ≤ T)).trans hB
  omega

end Erdos1052Seed

#print axioms Erdos1052Seed.small_seed_prime_eq_257
#print axioms Erdos1052Seed.window_count
#print axioms Erdos1052Seed.many_small_outsideSeed
#print axioms Erdos1052Seed.finite_bounded_outsideSeed
