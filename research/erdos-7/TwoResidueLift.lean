import FormalConjectures.ErdosProblems.«7»

/-! A sufficient condition for the odd covering problem using two residues per cofactor. -/

namespace OddCoverLift

/-- Transport a finite covering of the natural numbers to the exact integer ideal target. -/
theorem ofNaturalCover {ι : Type} [Fintype ι] (m a : ι → ℕ)
    (hinj : Function.Injective m) (hgt : ∀ i, 1 < m i) (hodd : ∀ i, Odd (m i))
    (hcover : ∀ n : ℕ, ∃ i, a i ≡ n [MOD m i]) : type_of% @Erdos7.erdos_7 := by
  classical
  let P := Finset.univ.prod m
  have hP : 0 < P := Finset.prod_pos fun i _ => by have := hgt i; omega
  let I : ι → Ideal ℤ := fun i => Ideal.span {(m i : ℤ)}
  have gen (i : ι) : (m i : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : ι) : I i ≠ ⊤ := by
    intro eq
    have h1 : (1 : ℤ) ∈ I i := eq ▸ trivial
    have hd : (m i : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp h1
    have hn : m i ∣ 1 := by exact_mod_cast hd
    exact (ne_of_gt (hgt i)) (Nat.dvd_one.mp hn)
  refine ⟨{ ι := ι, residue := fun i => (a i : ℤ), moduli := I,
            unionCovers := ?_, ne_bot := ?_, ne_top := proper, injective_moduli := ?_ }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    let n := (z % (P : ℤ)).toNat
    have hn : (n : ℤ) = z % (P : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    obtain ⟨i, hi⟩ := hcover n
    have hm : m i ∣ P := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have hnm : (n : ℤ) ≡ z [ZMOD (m i : ℤ)] := by
      rw [hn]
      exact (Int.mod_modEq z P).of_dvd (by exact_mod_cast hm)
    have hz := (Int.natCast_modEq_iff.mpr hi).trans hnm
    apply Set.mem_iUnion.mpr
    exact ⟨i, (a i : ℤ), rfl, z - a i, Ideal.mem_span_singleton.mpr hz.dvd, by abel_nf⟩
  · intro i eq
    have hmem := gen i
    rw [eq, Ideal.mem_bot] at hmem
    have := hgt i
    omega
  · intro i j eq
    apply hinj
    apply Nat.dvd_antisymm
    · have hj : (m j : ℤ) ∈ I i := eq ▸ gen j
      have hh : (m i : ℤ) ∣ m j := Ideal.mem_span_singleton.mp hj
      exact_mod_cast hh
    · have hi : (m i : ℤ) ∈ I j := eq ▸ gen i
      have hh : (m j : ℤ) ∣ m i := Ideal.mem_span_singleton.mp hi
      exact_mod_cast hh
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have h : (2 : ℤ) ∣ (m i : ℤ) := Ideal.mem_span_singleton.mp (hle (gen i))
    have he : 2 ∣ m i := by exact_mod_cast h
    obtain ⟨s, hs⟩ := hodd i
    obtain ⟨t, ht⟩ := he
    omega

/-- Different cofactor/exponent pairs give different moduli. -/
theorem tag_unique {i j d e : ℕ} (hd : ¬ 3 ∣ d) (he : ¬ 3 ∣ e)
    (h : 3 ^ i * d = 3 ^ j * e) : i = j ∧ d = e := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      exfalso
      apply hd
      simp only [pow_zero, one_mul] at h
      rw [h, pow_succ]
      exact ⟨3 ^ j * e, by ac_rfl⟩
  | succ i ih =>
    cases j with
    | zero =>
      exfalso
      apply he
      simp only [pow_zero, one_mul] at h
      rw [← h, pow_succ]
      exact ⟨3 ^ i * d, by ac_rfl⟩
    | succ j =>
      simp only [pow_succ'] at h
      have h' : 3 ^ i * d = 3 ^ j * e := by
        rw [mul_assoc, mul_assoc] at h
        omega
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- Below a fixed depth, the first nonzero ternary digit is 1 or 2. -/
theorem first_digit (n depth : ℕ) (h : ¬ 3 ^ depth ∣ n) :
    ∃ i < depth, n ≡ 3 ^ i [MOD 3 ^ (i+1)] ∨ n ≡ 2 * 3 ^ i [MOD 3 ^ (i+1)] := by
  obtain ⟨i, u, ht, hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n)
    (by intro hz; simp [hz] at h) 3 (by decide)
  have hi : i < depth := by
    by_contra! hi
    exact h (dvd_trans (pow_dvd_pow 3 hi) ⟨u, hu⟩)
  refine ⟨i, hi, ?_⟩
  have hmod : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · left
    have h1' : u ≡ 1 [MOD 3] := h1
    simpa [hu, pow_succ] using h1'.mul_left' (3 ^ i)
  · right
    have h2' : u ≡ 2 [MOD 3] := h2
    simpa [hu, pow_succ, mul_comm] using h2'.mul_left' (3 ^ i)

private def crt (j d high low : ℕ) : ℕ :=
  if h : (3 ^ j).Coprime d then Nat.chineseRemainder h high low else 0

private theorem crt_hits {j d n high low : ℕ} (hc : (3 ^ j).Coprime d)
    (hh : n ≡ high [MOD 3 ^ j]) (hl : n ≡ low [MOD d]) :
    crt j d high low ≡ n [MOD 3 ^ j * d] := by
  rw [crt, dif_pos hc]
  exact (Nat.chineseRemainder_modEq_unique hc hh hl).symm

/-- A cover using at most two residues for each modulus coprime to six
gives a strict odd cover. The parameter q is an odd cofactor reserved for closing
the final ternary branch. -/
theorem liftWithSpare (D : Finset ℕ) (a b : ℕ → ℕ) (q : ℕ)
    (hq : 1 < q) (hqodd : Odd q) (hq3 : ¬ 3 ∣ q) (hqD : q ∉ D)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d)
    (cover : ∀ n, ∃ d ∈ D, a d ≡ n [MOD d] ∨ b d ≡ n [MOD d]) :
    type_of% @Erdos7.erdos_7 := by
  classical
  let E := insert 1 (insert q D)
  let I := (({0} : Finset ℕ) ×ˢ D) ∪ (Finset.Icc 1 q ×ˢ E)
  let m (v : ↥I) := 3 ^ v.val.1 * v.val.2
  let res (v : ↥I) := if v.val.1 = 0 then a v.val.2 else
    crt v.val.1 v.val.2
      (if v.val.2 = 1 then 3 ^ (v.val.1 - 1) else
        if v.val.2 = q then 0 else 2 * 3 ^ (v.val.1 - 1))
      (if v.val.2 = q then v.val.1 - 1 else b v.val.2)
  have split (v : ↥I) : (v.val.1 = 0 ∧ v.val.2 ∈ D) ∨
      (1 ≤ v.val.1 ∧ v.val.1 ≤ q) ∧ (v.val.2 = 1 ∨ v.val.2 = q ∨ v.val.2 ∈ D) := by
    simpa only [I, E, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc, Finset.mem_insert] using v.property
  have cofactor (v : ↥I) : 0 < v.val.2 ∧ Odd v.val.2 ∧ ¬ 3 ∣ v.val.2 := by
    rcases split v with ⟨_, hd⟩ | ⟨_, hd | hd | hd⟩
    · obtain ⟨h, ho, hc⟩ := hD _ hd
      exact ⟨by omega, ho, hc⟩
    · rw [hd]
      decide
    · rw [hd]
      exact ⟨by omega, hqodd, hq3⟩
    · obtain ⟨h, ho, hc⟩ := hD _ hd
      exact ⟨by omega, ho, hc⟩
  have atZero {d : ℕ} (hd : d ∈ D) : (0, d) ∈ I := by simp [I, hd]
  have atLevel {j d : ℕ} (hj : 1 ≤ j) (hj' : j ≤ q)
      (hd : d = 1 ∨ d = q ∨ d ∈ D) : (j, d) ∈ I := by
    exact Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj, hj'⟩, by simpa [E] using hd⟩)
  apply ofNaturalCover m res
  · intro v w eq
    have h := tag_unique (cofactor v).2.2 (cofactor w).2.2 eq
    exact Subtype.ext (Prod.ext h.1 h.2)
  · intro v
    rcases split v with ⟨h0, hd⟩ | ⟨⟨hj, _⟩, _⟩
    · simpa [m, h0] using (hD _ hd).1
    · have hp : 1 < 3 ^ v.val.1 := one_lt_pow₀ (by decide) (by omega)
      exact hp.trans_le (Nat.le_mul_of_pos_right _ (cofactor v).1)
  · intro v
    exact (by decide : Odd (3 : ℕ)).pow.mul (cofactor v).2.1
  · intro n
    obtain ⟨d, hd, ha | hb⟩ := cover n
    · exact ⟨⟨(0, d), atZero hd⟩, by simpa [m, res] using ha⟩
    · have hq1 : q ≠ 1 := by omega
      by_cases hn : 3 ^ q ∣ n
      · let k := n % q
        have hk : k < q := Nat.mod_lt n (by omega)
        let v : ↥I := ⟨(k + 1, q), atLevel (by omega) (by omega) (Or.inr (Or.inl rfl))⟩
        have hc : (3 ^ (k + 1)).Coprime q :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr hq3).pow_left _
        have hn0 : n ≡ 0 [MOD 3 ^ (k + 1)] := Nat.modEq_zero_iff_dvd.mpr
          (dvd_trans (pow_dvd_pow 3 (by omega : k + 1 ≤ q)) hn)
        refine ⟨v, ?_⟩
        simpa [m, res, v, hq1] using crt_hits hc hn0 (Nat.mod_modEq n q).symm
      · obtain ⟨k, hk, h1 | h2⟩ := first_digit n q hn
        · let v : ↥I := ⟨(k + 1, 1), atLevel (by omega) (by omega) (Or.inl rfl)⟩
          have hc : (3 ^ (k + 1)).Coprime 1 := Nat.coprime_one_right _
          refine ⟨v, ?_⟩
          simpa [m, res, v, Ne.symm hq1] using
            crt_hits hc h1 (show n ≡ b 1 [MOD 1] by change n % 1 = b 1 % 1; omega)
        · let v : ↥I := ⟨(k + 1, d), atLevel (by omega) (by omega) (Or.inr (Or.inr hd))⟩
          have h1d : d ≠ 1 := ne_of_gt (hD _ hd).1
          have hqd : d ≠ q := fun h => hqD (h ▸ hd)
          have hc : (3 ^ (k + 1)).Coprime d :=
            (Nat.prime_three.coprime_iff_not_dvd.mpr (hD _ hd).2.2).pow_left _
          refine ⟨v, ?_⟩
          simpa [m, res, v, h1d, hqd] using crt_hits hc h2 hb.symm

/-- Only the two-residue covering remains to be supplied. -/
theorem twoResidueLift (D : Finset ℕ) (a b : ℕ → ℕ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d)
    (cover : ∀ n, ∃ d ∈ D, a d ≡ n [MOD d] ∨ b d ≡ n [MOD d]) :
    type_of% @Erdos7.erdos_7 := by
  let t := D.sup id + 1
  apply liftWithSpare D a b (6*t + 1) (by dsimp [t]; omega)
    ⟨3*t, by omega⟩ (by omega) _ hD cover
  intro h
  have hle : 6*t + 1 ≤ D.sup id := Finset.le_sup (f := id) h
  dsimp [t] at hle
  omega

end OddCoverLift
