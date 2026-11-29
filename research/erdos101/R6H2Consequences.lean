import research.erdos101.R6H2Counterexample
import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1
import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3
import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4
import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1

/-! Four consequences for merged descendants of the refuted parent. For each
reduction the other hypothesis, H1, already has a merged proof. -/

/- Existing H1 proof from https://github.com/lefttosolve2/open-math-agents/blob/6bf93745c3c2391a6934255e4e65586575797df8/proofs/Erdos101.erdos_101.R6.H2.R1.H1.lean . Only its exported theorem name was changed to load these proofs together. -/
/-
# Four-partite rainbow partitioning of dual 4-fold concurrency vertices (`Erdos101.R6.H2.R1.H1`)

Averaging over all `4 ^ A.card` functions `χ : A → Fin 4`, each four-element concurrency fiber
`F_q = {a ∈ A : q 1 = a 0 * q 0 - a 1}` receives all four distinct colors on exactly
`24 * 4 ^ (A.card - 4)` colorings (probability `24 / 256 = 3 / 32`). By pigeonhole, some coloring
produces pairwise-disjoint `A0, A1, A2, A3 ⊆ A` and `Q' ⊆ Q` with `|Q'| ≥ (3 / 32) η |A|^2`.
-/

namespace OMA.E101_R6_H2_R1_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma card_colorings_rainbow {A F : Finset ℝ²} (hFA : F ⊆ A) (hF4 : F.card = 4) :
    32 * ((Finset.univ : Finset (A → Fin 4)).filter (fun χ =>
      ∀ i : Fin 4, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)).card =
      3 * 4 ^ A.card := by
  -- Biject good colorings with (bijections F ≃ Fin 4) × ((A \ F) → Fin 4)
  let Good := (Finset.univ : Finset (A → Fin 4)).filter (fun χ =>
    ∀ i : Fin 4, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)
  let R := A \ F
  let BijF := (Finset.univ : Finset (F → Fin 4)).filter Function.Bijective
  let Rest := (Finset.univ : Finset (R → Fin 4))
  have hBij_card : BijF.card = 24 := by
    have heq : BijF.card = Fintype.card (F ≃ Fin 4) := by
      refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ h; funext x; exact congrFun (congrArg DFunLike.coe h) x
      · intro e _
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext x; rfl⟩
    have eF : F ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hF4])
    rw [heq, Fintype.card_congr (Equiv.equivCongr eF (Equiv.refl (Fin 4))), Fintype.card_perm]
    simp [Nat.factorial]
  have hRest_card : Rest.card = 4 ^ (A.card - 4) := by
    simp only [Rest, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFA, hF4]
  have hGood_card : Good.card = BijF.card * Rest.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun χ _ => (fun x : F => χ ⟨x.1, hFA x.2⟩, fun y : R => χ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      ?_ ?_ ?_
    · intro χ hχ
      have h1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hsurj : Function.Surjective (fun x : F => χ ⟨x.1, hFA x.2⟩) := by
        intro i
        have hpos : 0 < (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card := by rw [h1 i]; decide
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨haF, _, hχa⟩ := Finset.mem_filter.mp ha
        exact ⟨⟨a, haF⟩, hχa⟩
      exact ⟨(Finite.injective_iff_surjective_of_equiv
        (Fintype.equivFinOfCardEq (by simp [hF4]))).mpr hsurj, hsurj⟩
    · intro χ₁ _ χ₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext ⟨a, ha⟩
      by_cases haF : a ∈ F
      · exact congrFun h1 ⟨a, haF⟩
      · exact congrFun h2 ⟨a, Finset.mem_sdiff.mpr ⟨ha, haF⟩⟩
    · rintro ⟨f, g⟩ hfg
      obtain ⟨hf, _⟩ := Finset.mem_product.mp hfg
      have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      let χ : A → Fin 4 := fun x =>
        if hx : x.1 ∈ F then f ⟨x.1, hx⟩ else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      refine ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · obtain ⟨⟨a₀, ha₀F⟩, ha₀eq⟩ := hbij.2 i
        have hfilt : F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i) = {a₀} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨haF, hA', hχa⟩
            simp only [χ, dif_pos haF] at hχa
            have : (⟨a, haF⟩ : F) = ⟨a₀, ha₀F⟩ := hbij.1 (hχa.trans ha₀eq.symm)
            exact congrArg Subtype.val this
          · rintro rfl
            exact ⟨ha₀F, hFA ha₀F, by simp [χ, dif_pos ha₀F, ha₀eq]⟩
        rw [hfilt, Finset.card_singleton]
      · ext x
        · simp [χ, dif_pos x.2]
        · have hxF : x.1 ∉ F := (Finset.mem_sdiff.mp x.2).2
          simp [χ, dif_neg hxF]
  have h4le : 4 ≤ A.card := hF4 ▸ Finset.card_le_card hFA
  have hpow : 4 ^ A.card = 256 * 4 ^ (A.card - 4) := by
    have : A.card = 4 + (A.card - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [hGood_card, hBij_card, hRest_card, hpow]
  ring

theorem rainbow_dual_partition : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 := by
  intro η hη
  refine ⟨(3 : ℝ) / 32 * η, by positivity, 0, ?_⟩
  intro A Q _ _ hQ4 hQcard
  let inc : ℝ² → ℝ² → Prop := fun q a => q 1 = a 0 * q 0 - a 1
  let part : (A → Fin 4) → Fin 4 → Finset ℝ² := fun χ i =>
    A.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)
  let Qgood : (A → Fin 4) → Finset ℝ² := fun χ =>
    Q.filter (fun q => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)
  have hsum : ∑ χ : A → Fin 4, 32 * (Qgood χ).card = 3 * 4 ^ A.card * Q.card := by
    have h1 : ∑ χ : A → Fin 4, 32 * (Qgood χ).card =
        32 * ∑ q ∈ Q, ((Finset.univ : Finset (A → Fin 4)).filter
          (fun χ => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)).card := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Qgood, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have heach : ∀ q ∈ Q, 32 * ((Finset.univ : Finset (A → Fin 4)).filter
        (fun χ => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)).card = 3 * 4 ^ A.card := by
      intro q hq
      have hsame : ∀ (χ : A → Fin 4) (i : Fin 4),
          (part χ i).filter (inc q) =
          (A.filter (inc q)).filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i) := by
        intro χ i; ext a; simp [part, and_assoc, and_comm]
      simp_rw [hsame]
      exact card_colorings_rainbow (Finset.filter_subset _ _) (hQ4 q hq)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have huniv_ne : (Finset.univ : Finset (A → Fin 4)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun χ : A → Fin 4 => (Qgood χ).card) huniv_ne
  have hcard_univ : (Finset.univ : Finset (A → Fin 4)).card = 4 ^ A.card := by
    simp
  have hge_nat : 3 * Q.card ≤ 32 * (Qgood χ).card := by
    have hle : ∑ ψ : A → Fin 4, 32 * (Qgood ψ).card ≤
        4 ^ A.card * (32 * (Qgood χ).card) := by
      calc
        ∑ ψ : A → Fin 4, 32 * (Qgood ψ).card
            ≤ ∑ _ψ : A → Fin 4, 32 * (Qgood χ).card :=
              Finset.sum_le_sum fun ψ _ => Nat.mul_le_mul_left 32 (hmax ψ (Finset.mem_univ _))
        _ = 4 ^ A.card * (32 * (Qgood χ).card) := by rw [Finset.sum_const, smul_eq_mul, hcard_univ]
    rw [hsum] at hle
    have h4pos : 0 < 4 ^ A.card := by positivity
    have hmul : 4 ^ A.card * (3 * Q.card) ≤ 4 ^ A.card * (32 * (Qgood χ).card) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul h4pos
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part χ i) (part χ j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hi hj
    obtain ⟨_, ha, h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hj
    exact hij (h1.symm.trans h2)
  refine ⟨part χ 0, part χ 1, part χ 2, part χ 3, Qgood χ,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), ?_, ?_⟩
  · have hgeR : 3 * (Q.card : ℝ) ≤ 32 * ((Qgood χ).card : ℝ) := by exact_mod_cast hge_nat
    linarith
  · intro q hq
    have h := (Finset.mem_filter.mp hq).2
    exact ⟨h 0, h 1, h 2, h 3⟩

end OMA.E101_R6_H2_R1_H1

theorem OMA.DualBranchProof.R1_H1 : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 :=
  OMA.E101_R6_H2_R1_H1.rainbow_dual_partition

/- Existing H1 proof from https://github.com/lefttosolve2/open-math-agents/blob/0621494de4f0c52c83d31c3f1dbff6a4dd13ff97/proofs/Erdos101.erdos_101.R6.H2.R3.H1.lean . Only its exported theorem name was changed to load these proofs together. -/
open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R6_H2_R3
open scoped Classical

private lemma partner_count {A T : Finset ℝ²} {b : ℝ²}
    (hb : ∀ q ∈ T, q 1 = b 0 * q 0 - b 1)
    (hc : ∀ q ∈ T, 1 < (A.filter fun a => q 1 = a 0 * q 0 - a 1).card) :
    T.card ≤ (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, q 1 = a 0 * q 0 - a 1).card := by
  have pick q (hq : q ∈ T) : ∃ a ∈ A, a ≠ b ∧ q 1 = a 0 * q 0 - a 1 := by
    obtain ⟨a, ha, hne⟩ := exists_mem_ne (hc q hq) b
    exact ⟨a, (mem_filter.mp ha).1, hne, (mem_filter.mp ha).2⟩
  let f q := if hq : q ∈ T then (pick q hq).choose else b
  have hf q (hq : q ∈ T) : f q ∈ A ∧ f q ≠ b ∧ q 1 = (f q) 0 * q 0 - (f q) 1 := by
    simpa only [f, dif_pos hq] using (pick q hq).choose_spec
  exact card_le_card_of_injOn f
    (fun q hq => mem_filter.mpr ⟨(hf q hq).1, (hf q hq).2.1, q, hq, (hf q hq).2.2⟩)
    fun q hq r hr he => dual_two_lines_inter_unique (hf q hq).2.1 (hf q hq).2.2 (hb q hq)
      (he ▸ (hf r hr).2.2) (hb r hr)

theorem OMA.DualBranchProof.R3_H1 : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  intro η hη
  refine ⟨η ^ 2 / 2, by positivity, ⌈2 / η⌉₊, ?_⟩
  intro A Q hNA _ hfour hdeg
  have hsize : 2 ≤ η * (A.card : ℝ) := by
    have := (div_le_iff₀ hη).mp ((Nat.le_ceil (2 / η)).trans (by exact_mod_cast hNA : (⌈2 / η⌉₊ : ℝ) ≤ A.card))
    linarith
  have hn : 0 < (A.card : ℝ) := by nlinarith
  obtain ⟨a₁, h₁⟩ := card_pos.mp (show 0 < A.card by exact_mod_cast hn)
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  let P (b : ℝ²) := Q.filter (inc b)
  let S := A.filter fun b => b ≠ a₁ ∧ ∃ q ∈ P a₁, inc b q
  have cross q (hq : q ∈ Q) : 1 < (A.filter (inc · q)).card := by rw [hfour q hq]; decide
  have hS : η * A.card ≤ (S.card : ℝ) := (hdeg a₁ h₁).trans <| by
    exact_mod_cast partner_count (fun q h => (mem_filter.mp h).2)
      (fun q h => cross q (mem_filter.mp h).1)
  let R (b a : ℝ²) := a ≠ a₁ ∧ a ≠ b ∧ ∃ q₁ q₂ : ℝ², q₁ ∈ Q ∧ q₂ ∈ Q ∧
    q₁ ≠ q₂ ∧ inc a₁ q₁ ∧ inc b q₁ ∧ inc a q₂ ∧ inc b q₂
  have rows b (hb : b ∈ S) : η * A.card / 2 ≤ ((A.bipartiteAbove R b).card : ℝ) := by
    obtain ⟨hbA, hbne, q₁, hq₁, hb₁⟩ := mem_filter.mp hb
    obtain ⟨hq₁Q, ha₁⟩ := mem_filter.mp hq₁
    let T := (P b).erase q₁
    have hT q (hq : q ∈ T) := mem_erase.mp hq
    have hc := partner_count (fun q h => (mem_filter.mp (hT q h).2).2)
      (fun q h => cross q (mem_filter.mp (hT q h).2).1)
    have hsub : (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, inc a q) ⊆ A.bipartiteAbove R b := by
      intro a ha
      obtain ⟨haA, hab, q₂, hq₂, ha₂⟩ := mem_filter.mp ha
      obtain ⟨hne, hq₂P⟩ := hT q₂ hq₂
      obtain ⟨hq₂Q, hb₂⟩ := mem_filter.mp hq₂P
      exact mem_filter.mpr ⟨haA, fun h => hne (dual_two_lines_inter_unique hbne hb₂ (h ▸ ha₂) hb₁ ha₁),
        hab, q₁, q₂, hq₁Q, hq₂Q, hne.symm, ha₁, hb₁, ha₂, hb₂⟩
    have hcount : ((P b).card : ℝ) ≤ (A.bipartiteAbove R b).card + 1 := by
      have he : T.card + 1 = (P b).card := card_erase_add_one (mem_filter.mpr ⟨hq₁Q, hb₁⟩)
      exact_mod_cast he ▸ Nat.add_le_add_right (hc.trans (card_le_card hsub)) 1
    linarith [hdeg b hbA]
  obtain ⟨a₂, h₂, hmax⟩ := exists_max_image A (fun a => (S.bipartiteBelow R a).card) ⟨a₁, h₁⟩
  let B := S.bipartiteBelow R a₂
  have havg := card_nsmul_le_card_nsmul (R := ℝ) R rows
    (show ∀ a ∈ A, ((S.bipartiteBelow R a).card : ℝ) ≤ B.card from fun a ha => by exact_mod_cast hmax a ha)
  simp only [nsmul_eq_mul] at havg
  have hB : η ^ 2 / 2 * A.card ≤ (B.card : ℝ) :=
    le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ η * A.card / 2)]) hn
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < η ^ 2 / 2 * A.card) hB)
  have info x (hx : x ∈ B) := (mem_bipartiteBelow R).mp hx
  exact ⟨a₁, a₂, h₁, h₂, (info b hb).2.1.symm, B,
    fun x hx => (mem_filter.mp (info x hx).1).1,
    fun h => (mem_filter.mp (info a₁ h).1).2.1 rfl,
    fun h => (info a₂ h).2.2.1 rfl, hB, fun x hx => (info x hx).2.2.2⟩

/- Existing H1 proof from https://github.com/lefttosolve2/open-math-agents/blob/b76e641e1140d948ed74940c421abc556a31ea85/proofs/Erdos101.erdos_101.R6.H2.R4.H1.lean . Only its exported theorem name was changed to load these proofs together. -/
-- Step Erdos101.erdos_101.R6.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R4
-- Credit: @futurum-dev
-- Uses dual_star_degree_bound of the reduction file.

/- Dyadic pigeonhole on the degrees deg(a) = |{q in Q : a incident to q}|. With n = |A| and m = ceil(eta n) every
degree lies in [m, n / 3], hence in a dyadic window [m 2^j, m 2^(j+1)) with 2^j <= 1 / (3 eta), so j <= K = ceil(1 / eta).
One of the K + 1 windows contains at least n / (K + 1) points of A (integer division), which is at least
n / (2 (K + 1)) once n >= K + 1. Take B that window, D = m 2^j and c = min(1, eta) / (2 (K + 1)). -/

open EuclideanGeometry in
open scoped Classical in
theorem OMA.DualBranchProof.R4_H1 : OMA.R_Erdos101_erdos_101_R6_H2_R4.H1 := by
  intro η hη
  have hk1 : (0 : ℝ) < 2 * ((⌈1 / η⌉₊ : ℝ) + 1) := by positivity
  refine ⟨min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)), div_pos (lt_min one_pos hη) hk1, ⌈1 / η⌉₊ + 1, ?_⟩
  intro A Q hN h4 hQ4 hdeg hQ
  have hnpos : 0 < A.card := by omega
  have hnposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hnpos
  have hm1 : η * (A.card : ℝ) ≤ (⌈η * (A.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hmpos : 0 < ⌈η * (A.card : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlow : ∀ a ∈ A, ⌈η * (A.card : ℝ)⌉₊ ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card :=
    fun a ha => Nat.ceil_le.mpr (hdeg a ha)
  have hup : ∀ a ∈ A, 3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card - 1 :=
    fun a ha => OMA.R_Erdos101_erdos_101_R6_H2_R4.dual_star_degree_bound hQ4 ha
  -- the dyadic window of a point
  have hwin : ∀ a ∈ A,
      ⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ∧
      (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card <
        2 * (⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊)) := by
    intro a ha
    have ht : (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊ ≠ 0 :=
      (Nat.div_pos (hlow a ha) hmpos).ne'
    have e1 := Nat.pow_log_le_self 2 ht
    have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
      ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊)
    have e3 := Nat.div_mul_le_self (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
      ⌈η * (A.card : ℝ)⌉₊
    have e4 := Nat.lt_mul_div_succ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card hmpos
    constructor
    · calc ⌈η * (A.card : ℝ)⌉₊ * 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊)
          ≤ ⌈η * (A.card : ℝ)⌉₊ * ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊) := Nat.mul_le_mul_left _ e1
        _ ≤ _ := by rw [mul_comm]; exact e3
    · calc (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          < ⌈η * (A.card : ℝ)⌉₊ * ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊ + 1) := e4
        _ ≤ ⌈η * (A.card : ℝ)⌉₊ * 2 ^ (Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
            ⌈η * (A.card : ℝ)⌉₊) + 1) := Nat.mul_le_mul_left _ e2
        _ = _ := by rw [pow_succ]; ring
  have hmaps : ∀ a ∈ A, Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
      ⌈η * (A.card : ℝ)⌉₊) ∈ Finset.range (⌈1 / η⌉₊ + 1) := by
    intro a ha
    have w := (hwin a ha).1
    have u := hup a ha
    have wR : (⌈η * (A.card : ℝ)⌉₊ : ℝ) * (2 : ℝ) ^ Nat.log 2
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊) ≤
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by exact_mod_cast w
    have uR : ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ≤ (A.card : ℝ) := by
      have : (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2
        ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊) := by positivity
    have h1 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) * η * (A.card : ℝ) ≤ 1 * (A.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm1 hp
      nlinarith
    have h2 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) * η ≤ 1 := le_of_mul_le_mul_right h1 hnposR
    have h3 : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ 1 / η := (le_div_iff₀ hη).mpr h2
    have h4' : (2 : ℝ) ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ (⌈1 / η⌉₊ : ℝ) := h3.trans (Nat.le_ceil _)
    have h5 : 2 ^ Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) ≤ ⌈1 / η⌉₊ := by exact_mod_cast h4'
    have h6 := Nat.lt_two_pow_self (n := Nat.log 2
      ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card / ⌈η * (A.card : ℝ)⌉₊))
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨j0, -, hB⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (n := A.card / (⌈1 / η⌉₊ + 1)) (by rw [Finset.card_range]; exact Nat.mul_div_le _ _)
  have hq1 : 1 ≤ A.card / (⌈1 / η⌉₊ + 1) := Nat.div_pos hN (Nat.succ_pos _)
  have hlt := Nat.lt_mul_div_succ A.card (Nat.succ_pos ⌈1 / η⌉₊)
  have hBR : (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤
      ((A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0)).card : ℝ) := by
    have hq1R : (1 : ℝ) ≤ ((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hq1
    have hltR : (A.card : ℝ) < ((⌈1 / η⌉₊ : ℝ) + 1) * (((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have hBR' : ((A.card / (⌈1 / η⌉₊ + 1) : ℕ) : ℝ) ≤
        ((A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
          ⌈η * (A.card : ℝ)⌉₊) = j0)).card : ℝ) := by exact_mod_cast hB
    rw [div_le_iff₀ hk1]
    have hK : (0 : ℝ) ≤ (⌈1 / η⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hBpos : 0 < (A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0)).card := lt_of_lt_of_le hq1 hB
  have hDR : η * (A.card : ℝ) ≤ ((⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
    have : ⌈η * (A.card : ℝ)⌉₊ ≤ ⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hR : (⌈η * (A.card : ℝ)⌉₊ : ℝ) ≤ ((⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hc1 : min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤ 1 / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hk1.le
  have hc2 : min 1 η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) ≤ η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hk1.le
  refine ⟨A.filter (fun a => Nat.log 2 ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card /
        ⌈η * (A.card : ℝ)⌉₊) = j0), ⌈η * (A.card : ℝ)⌉₊ * 2 ^ j0, Finset.filter_subset _ _, ?_, hDR,
    ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 hnposR.le
    have e : 1 / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (A.card : ℝ) =
        (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) := by ring
    linarith
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hBpos
    obtain ⟨haA, hj⟩ := Finset.mem_filter.mp ha
    have w := (hwin a haA).1
    rw [hj] at w
    have u := hup a haA
    omega
  · have h1 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (A.card : ℝ))
    have e : η / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (A.card : ℝ) ^ 2 =
        (A.card : ℝ) / (2 * ((⌈1 / η⌉₊ : ℝ) + 1)) * (η * (A.card : ℝ)) := by ring
    have h2 := mul_le_mul hBR hDR (by positivity) (Nat.cast_nonneg _)
    linarith
  · intro a ha
    obtain ⟨haA, hj⟩ := Finset.mem_filter.mp ha
    have w := hwin a haA
    rw [hj] at w
    exact w

/- Existing H1 proof from https://github.com/lefttosolve2/open-math-agents/blob/a63b2a12cc9927982e02d99637d4986b19eb7023/proofs/Erdos101.erdos_101.R6.H2.R1.H2.R1.H1.lean . Only its exported theorem name was changed to load these proofs together. -/
/-
# Step Erdos101.erdos_101.R6.H2.R1.H2.R1.H1

Four-partite minimum-degree peeling by a potential function. Put `κ = (c / 8) |A|` and
`Φ(S) = |S| - κ (|π₁ S| + |π₂ S| + |π₃ S| + |π₄ S|)`, where `πᵢ S` is the image of the `i`-th coordinate.
Take `R' ⊆ R` maximising `Φ`.
* Each `πᵢ R ⊆ Aᵢ ⊆ A`, so `Φ(R) ≥ c |A|² - 4 κ |A| = (c / 2) |A|²`, and `|R'| ≥ Φ(R') ≥ Φ(R)`.
* If `a ∈ πᵢ R'` lies in `d` quadruples of `R'`, deleting them gives `T ⊆ R` with `|T| = |R'| - d`,
  `|πᵢ T| ≤ |πᵢ R'| - 1` and `|πⱼ T| ≤ |πⱼ R'|`, so `Φ(T) ≥ Φ(R') - d + κ`; maximality gives `κ ≤ d`.
-/

-- Step Erdos101.erdos_101.R6.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R1.H2.R1
-- Credit: @SulkBash

namespace Erdos101Peel4

open Finset

/-- Deleting every element with `f`-value `a` removes exactly the fibre and the value `a` itself. -/
lemma peel {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (f : α → β) (a : β)
    (ha : a ∈ S.image f) :
    (S.filter (fun r => ¬ f r = a)).card + (S.filter (fun r => f r = a)).card = S.card ∧
    ((S.filter (fun r => ¬ f r = a)).image f).card + 1 ≤ (S.image f).card := by
  constructor
  · rw [add_comm]
    exact card_filter_add_card_filter_not _
  · have hsub : (S.filter (fun r => ¬ f r = a)).image f ⊆ (S.image f).erase a := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      obtain ⟨hrS, hra⟩ := mem_filter.mp hr
      exact mem_erase.mpr ⟨hra, mem_image_of_mem f hrS⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ha] at h
    have hpos : 0 < (S.image f).card := card_pos.mpr ⟨a, ha⟩
    omega

lemma image_filter_le {α β : Type*} [DecidableEq β] (S : Finset α) (p : α → Prop)
    [DecidablePred p] (g : α → β) :
    ((S.filter p).image g).card ≤ (S.image g).card :=
  card_le_card (image_subset_image (filter_subset _ _))

/-- The real-arithmetic core of the peeling step. -/
lemma step {t d s Y X κ : ℝ} (hκ : 0 ≤ κ) (hts : t + d = s) (hYX : Y + 1 ≤ X)
    (hmax : t - κ * Y ≤ s - κ * X) : κ ≤ d := by
  nlinarith [mul_le_mul_of_nonneg_left hYX hκ]

end Erdos101Peel4

open Finset Erdos101Peel4 EuclideanGeometry in
open scoped Classical in
theorem OMA.DualBranchProof.R1_H2_R1_H1 : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.H1 := by
  intro c hc A A0 A1 A2 A3 h0 h1 h2 h3 R hR hcard
  set κ : ℝ := c / 8 * (A.card : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Φ : Finset (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ := fun S =>
    (S.card : ℝ) - κ * (((S.image Prod.fst).card : ℝ) + ((S.image (fun r => r.2.1)).card : ℝ) +
      ((S.image (fun r => r.2.2.1)).card : ℝ) + ((S.image (fun r => r.2.2.2)).card : ℝ)) with hΦ
  obtain ⟨R', hR'mem, hmax⟩ := exists_max_image R.powerset Φ ⟨R, mem_powerset_self R⟩
  have hR'sub : R' ⊆ R := mem_powerset.mp hR'mem
  have himg : ∀ g : ℝ² × ℝ² × ℝ² × ℝ² → ℝ², (∀ r ∈ R, g r ∈ A) →
      ((R.image g).card : ℝ) ≤ A.card := by
    intro g hg
    exact_mod_cast card_le_card (fun b hb => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      exact hg r hr)
  have hi1 := himg Prod.fst (fun r hr => h0 (hR r hr).1)
  have hi2 := himg (fun r => r.2.1) (fun r hr => h1 (hR r hr).2.1)
  have hi3 := himg (fun r => r.2.2.1) (fun r hr => h2 (hR r hr).2.2.1)
  have hi4 := himg (fun r => r.2.2.2) (fun r hr => h3 (hR r hr).2.2.2)
  have hΦR : c / 2 * (A.card : ℝ) ^ 2 ≤ Φ R := by
    have hsum := mul_le_mul_of_nonneg_left
      (show ((R.image Prod.fst).card : ℝ) + ((R.image (fun r => r.2.1)).card : ℝ) +
        ((R.image (fun r => r.2.2.1)).card : ℝ) + ((R.image (fun r => r.2.2.2)).card : ℝ) ≤
        4 * (A.card : ℝ) by linarith) hκ0
    have h4 : κ * (4 * (A.card : ℝ)) = c / 2 * (A.card : ℝ) ^ 2 := by rw [hκ]; ring
    simp only [hΦ]
    linarith
  have hΦR' : Φ R ≤ Φ R' := hmax R (mem_powerset_self R)
  have hnn : 0 ≤ κ * (((R'.image Prod.fst).card : ℝ) + ((R'.image (fun r => r.2.1)).card : ℝ) +
      ((R'.image (fun r => r.2.2.1)).card : ℝ) + ((R'.image (fun r => r.2.2.2)).card : ℝ)) := by
    positivity
  refine ⟨R', hR'sub, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hΦ] at hΦR'
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' Prod.fst a ha
    have hT : R'.filter (fun r => ¬ r.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e2 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.1)
    have e3 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.1 = a)).image Prod.fst).card : ℝ) + 1 ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast hc2
    have e2' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e3' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    have e4' : (((R'.filter (fun r => ¬ r.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.1) a ha
    have hT : R'.filter (fun r => ¬ r.2.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.1 = a) Prod.fst
    have e3 := image_filter_le R' (fun r => ¬ r.2.1 = a) (fun r => r.2.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.2.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.1)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.1 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e3' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    have e4' : (((R'.filter (fun r => ¬ r.2.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.2.1) a ha
    have hT : R'.filter (fun r => ¬ r.2.2.1 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) Prod.fst
    have e2 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) (fun r => r.2.1)
    have e4 := image_filter_le R' (fun r => ¬ r.2.2.1 = a) (fun r => r.2.2.2)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.2.1)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e2' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e4' : (((R'.filter (fun r => ¬ r.2.2.1 = a)).image (fun r => r.2.2.2)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast e4
    linarith
  · intro a ha
    obtain ⟨hc1, hc2⟩ := peel R' (fun r => r.2.2.2) a ha
    have hT : R'.filter (fun r => ¬ r.2.2.2 = a) ∈ R.powerset :=
      mem_powerset.mpr ((filter_subset _ _).trans hR'sub)
    have hm := hmax _ hT
    have e1 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) Prod.fst
    have e2 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) (fun r => r.2.1)
    have e3 := image_filter_le R' (fun r => ¬ r.2.2.2 = a) (fun r => r.2.2.1)
    simp only [hΦ] at hm
    refine step hκ0 (by exact_mod_cast hc1) ?_ hm
    have hc2' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.2.2)).card : ℝ) + 1 ≤
        ((R'.image (fun r => r.2.2.2)).card : ℝ) := by exact_mod_cast hc2
    have e1' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image Prod.fst).card : ℝ) ≤
        ((R'.image Prod.fst).card : ℝ) := by exact_mod_cast e1
    have e2' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.1)).card : ℝ) := by exact_mod_cast e2
    have e3' : (((R'.filter (fun r => ¬ r.2.2.2 = a)).image (fun r => r.2.2.1)).card : ℝ) ≤
        ((R'.image (fun r => r.2.2.1)).card : ℝ) := by exact_mod_cast e3
    linarith

theorem OMA.DualBranchProof.R1_H2_false : ¬ OMA.R_Erdos101_erdos_101_R6_H2_R1.H2 :=
  fun h => OMA.disproof (OMA.R_Erdos101_erdos_101_R6_H2_R1.main OMA.DualBranchProof.R1_H1 h)

theorem OMA.DualBranchProof.R3_H2_false : ¬ OMA.R_Erdos101_erdos_101_R6_H2_R3.H2 :=
  fun h => OMA.disproof (OMA.R_Erdos101_erdos_101_R6_H2_R3.main OMA.DualBranchProof.R3_H1 h)

theorem OMA.DualBranchProof.R4_H2_false : ¬ OMA.R_Erdos101_erdos_101_R6_H2_R4.H2 :=
  fun h => OMA.disproof (OMA.R_Erdos101_erdos_101_R6_H2_R4.main OMA.DualBranchProof.R4_H1 h)

theorem OMA.DualBranchProof.R1_H2_R1_H2_false : ¬ OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.H2 :=
  fun h => OMA.DualBranchProof.R1_H2_false (OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.main OMA.DualBranchProof.R1_H2_R1_H1 h)
