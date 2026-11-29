import OMAReductions.R_Erdos101_erdos_101_R6
import Mathlib

/-!
# A counterexample to minimum-degree dual sparsity (Erdős 101, R6.H2)
This file combines the rectangle from @cbastean's issue #52467 with
@titoreinaldo's minimum-degree extraction from merged PR #44879.
The sources are https://github.com/lefttosolve2/open-math-agents/issues/52467
and https://github.com/lefttosolve2/open-math-agents/pull/44879. The two
components below are reproduced from those contributions.
Our final theorem applies extraction at density 1/256 and disproves the
entire R6.H2 step at density 1/512. The primal no-five conjecture allows
at most four points on vertical lines; the dual statement omits that
restriction on a parallel family.
-/

open EuclideanGeometry
open scoped Classical
namespace OMA.DualCore

private def onLine (a q : ℝ²) : Prop := q 1 = a 0 * q 0 - a 1

private theorem eq_of_coords {u v : ℝ²} (h : u 0 = v 0) (h' : u 1 = v 1) : u = v := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> assumption

private theorem unique_crossing {a b q r : ℝ²} (hne : a ≠ b)
    (haq : onLine a q) (hbq : onLine b q) (har : onLine a r) (hbr : onLine b r) : q = r := by
  unfold onLine at *
  have hdiff : a 0 - b 0 ≠ 0 := by
    intro h
    have he : a 0 = b 0 := sub_eq_zero.mp h
    rw [he] at haq
    exact hne (eq_of_coords he (by linarith))
  have hprod : (a 0 - b 0) * (q 0 - r 0) = 0 := by linarith [haq,hbq,har,hbr]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdiff)
  exact eq_of_coords hx (by rw [haq, har, hx])

private theorem pair_bound (B U : Finset ℝ²)
    (rich : ∀ q ∈ U, (B.filter (fun a => onLine a q)).card = 4) :
    U.card ≤ B.card * B.card := by
  classical
  have hex (q : ℝ²) (hq : q ∈ U) : ∃ w ∈ B ×ˢ B, w.1 ≠ w.2 ∧ onLine w.1 q ∧ onLine w.2 q := by
    have htwo : 1 < (B.filter (fun a => onLine a q)).card := by rw [rich q hq]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨haB, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, hbq⟩ := Finset.mem_filter.mp hb
    exact ⟨(a,b), Finset.mem_product.mpr ⟨haB,hbB⟩, hab, haq, hbq⟩
  choose f hf hne h1 h2 using hex
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun q => if h : q ∈ U then f q h else (0,0))
  · intro q hq
    change q ∈ U at hq
    change (if h : q ∈ U then f q h else (0,0)) ∈ B ×ˢ B
    simpa only [dif_pos hq] using hf q hq
  · intro q hq r hr he
    change q ∈ U at hq
    change r ∈ U at hr
    simp only [dif_pos hq, dif_pos hr] at he
    have e1 := h1 r hr
    have e2 := h2 r hr
    rw [← he] at e1 e2
    exact unique_crossing (hne q hq) (h1 q hq) (h2 q hq) e1 e2

private theorem extract (δ : ℝ) (hd : 0 < δ) (A Q : Finset ℝ²) (hne : 0 < A.card)
    (four : ∀ q ∈ Q, (A.filter (fun a => onLine a q)).card = 4)
    (dense : δ * (A.card : ℝ)^2 ≤ Q.card) :
    ∃ B U : Finset ℝ², B ⊆ A ∧ U ⊆ Q ∧ (δ/2) * (A.card : ℝ) ≤ B.card ∧
      (δ/2) * (B.card : ℝ)^2 ≤ U.card ∧
      (∀ q ∈ U, (B.filter (fun a => onLine a q)).card = 4) ∧
      ∀ a ∈ B, (δ/2) * (B.card : ℝ) ≤ (U.filter (fun q => onLine a q)).card := by
  classical
  let keep (B : Finset ℝ²) := Q.filter (fun q => ∀ a ∈ A, onLine a q → a ∈ B)
  let t : ℝ := δ/2 * A.card
  let score (B : Finset ℝ²) : ℝ := (keep B).card - t * B.card
  obtain ⟨B, hB, best⟩ := Finset.exists_max_image A.powerset score ⟨A, Finset.mem_powerset.mpr (fun _ h => h)⟩
  have hBA := Finset.mem_powerset.mp hB
  have keepA : keep A = Q := by
    apply Finset.filter_true_of_mem
    exact fun _ _ _ ha _ => ha
  have hscore := best A (Finset.mem_powerset.mpr (fun _ h => h))
  dsimp only [score] at hscore
  rw [keepA] at hscore
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hdense : δ/2 * (A.card : ℝ)^2 ≤ (keep B).card := by
    have hmul := mul_nonneg ht (Nat.cast_nonneg B.card : 0 ≤ (B.card : ℝ))
    dsimp only [t] at hscore hmul
    nlinarith
  have rich (q : ℝ²) (hq : q ∈ keep B) : (B.filter (fun a => onLine a q)).card = 4 := by
    obtain ⟨hqQ,allB⟩ := Finset.mem_filter.mp hq
    rw [← four q hqQ]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hBA h.1,h.2⟩, fun h => ⟨allB a h.1 h.2,h.2⟩⟩
  have hba : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hBA
  have hbound : ((keep B).card : ℝ) ≤ B.card * A.card := by
    exact_mod_cast (pair_bound B (keep B) rich).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hBA))
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast hne
  refine ⟨B,keep B,hBA,Finset.filter_subset _ _, ?_,?_,rich,?_⟩
  · apply (le_of_mul_le_mul_right (a := (A.card : ℝ)) ?_ hpos)
    nlinarith
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hba 2) (by positivity)).trans hdense
  · intro a ha
    have hopt := best (B.erase a) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBA))
    have hpart : keep (B.erase a) = (keep B).filter (fun q => ¬ onLine a q) := by
      ext q
      simp only [keep, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hm⟩
        exact ⟨⟨hq, fun b hb hl => (hm b hb hl).2⟩, fun hl => (hm a (hBA ha) hl).1 rfl⟩
      · rintro ⟨⟨hq, hm⟩, hn⟩
        exact ⟨hq, fun b hb hl => ⟨fun h => hn (h ▸ hl), hm b hb hl⟩⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := keep B) (fun q => onLine a q)
    rw [← hpart] at hsum
    have hsum' : (((keep B).filter (fun q => onLine a q)).card : ℝ) + (keep (B.erase a)).card = (keep B).card := by exact_mod_cast hsum
    have hcard : ((B.erase a).card : ℝ) + 1 = B.card := by exact_mod_cast Finset.card_erase_add_one ha
    dsimp only [score] at hopt
    have ht' : t ≤ (((keep B).filter (fun q => onLine a q)).card : ℝ) := by nlinarith [congrArg (fun x : ℝ => t*x) hcard]
    exact (mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ δ/2)).trans ht'

end OMA.DualCore

namespace Erdos101Vertical
open Finset MvPolynomial
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] private theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

private def lineParam (z : ℕ × ℕ) : Plane := pt z.1 z.2
private def vertex (z : ℕ × ℕ) : Plane := pt z.1 (-(z.2 : ℝ))

private theorem lineParam_inj : Function.Injective lineParam := by
  intro z w he
  apply Prod.ext
  · have hx : (z.1 : ℝ) = (w.1 : ℝ) := congrArg (fun p : Plane => p 0) he
    exact_mod_cast hx
  · have hy : (z.2 : ℝ) = (w.2 : ℝ) := congrArg (fun p : Plane => p 1) he
    exact_mod_cast hy

private theorem vertex_inj : Function.Injective vertex := by
  intro z w he
  apply Prod.ext
  · have hx : (z.1 : ℝ) = (w.1 : ℝ) := congrArg (fun p : Plane => p 0) he
    exact_mod_cast hx
  · have hy := congrArg (fun p : Plane => p 1) he
    change -(z.2 : ℝ) = -(w.2 : ℝ) at hy
    exact_mod_cast neg_inj.mp hy

def parameters (m : ℕ) : Finset Plane := ((range 4) ×ˢ range (4*m)).image lineParam
def queries (m : ℕ) : Finset Plane := ((range m) ×ˢ range m).image vertex

theorem parameters_card (m : ℕ) : (parameters m).card = 16*m := by
  simp only [parameters,card_image_of_injective _ lineParam_inj,card_product,card_range]
  ring

theorem queries_card (m : ℕ) : (queries m).card = m^2 := by
  simp [queries,card_image_of_injective _ vertex_inj,pow_two]

/-- Every query uses at most one parameter on each of the four vertical lines. -/
theorem all_at_most_four (m : ℕ) (q : Plane) :
    ((parameters m).filter (fun a => q 1 = a 0*q 0-a 1)).card ≤ 4 := by
  classical
  let f (i : ℕ) := pt i ((i : ℝ)*q 0-q 1)
  have incl : (parameters m).filter (fun a => q 1 = a 0*q 0-a 1) ⊆ (range 4).image f := by
    intro a ha
    obtain ⟨hs,he⟩ := mem_filter.mp ha
    obtain ⟨⟨i,j⟩,hw,rfl⟩ := mem_image.mp hs
    change q 1 = (i : ℝ)*q 0-(j : ℝ) at he
    exact mem_image.mpr ⟨i,(mem_product.mp hw).1,congrArg (pt i) (by linarith)⟩
  exact (card_le_card incl).trans (card_image_le.trans (by simp))

/-- A query indexed by (u,v) meets the parameters (i,iu+v) for all four i. -/
theorem each_exactly_four (m : ℕ) {q : Plane} (hq : q∈queries m) :
    ((parameters m).filter (fun a => q 1 = a 0*q 0-a 1)).card = 4 := by
  classical
  apply Nat.le_antisymm (all_at_most_four _ _)
  obtain ⟨⟨u,v⟩,hpair,rfl⟩ := mem_image.mp hq
  obtain ⟨hu,hv⟩ := mem_product.mp hpair
  have hu' := mem_range.mp hu
  have hv' := mem_range.mp hv
  let f (i : ℕ) := lineParam (i,i*u+v)
  have lower : (range 4).card ≤ ((parameters m).filter
      (fun a => vertex (u,v) 1 = a 0*vertex (u,v) 0-a 1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hlt := mem_range.mp hi
      have hprod := Nat.mul_le_mul_right u (show i≤3 by omega)
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(i,i*u+v),mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩,rfl⟩,?_⟩
      change -(v : ℝ) = (i : ℝ)*(u : ℝ)-((i*u+v : ℕ) : ℝ)
      push_cast
      ring
    · intro a _ b _ he
      exact congrArg Prod.fst (lineParam_inj he)
  simpa using lower

end
end Erdos101Vertical

namespace Erdos101Vertical
open OMA.DualCore

/-- The rectangular grid still violates sparsity after enforcing a uniform
minimum degree. The construction works above every size threshold with
exactly the same density constant in the degree and the conclusion. -/
theorem arbitrarily_large_dense_cores (N : ℕ) :
    ∃ B U : Finset Plane, N ≤ B.card ∧
      (∀ q : Plane, (B.filter (fun a => q 1 = a 0*q 0-a 1)).card ≤ 4) ∧
      (∀ q ∈ U, (B.filter (fun a => q 1 = a 0*q 0-a 1)).card = 4) ∧
      (∀ a ∈ B, (1/512:ℝ)*B.card ≤ (U.filter (fun q => q 1 = a 0*q 0-a 1)).card) ∧
      (1/512:ℝ)*(B.card:ℝ)^2 ≤ U.card := by
  classical
  let m := 32*(N+1)
  have hpos : 0 < (parameters m).card := by rw [parameters_card]; dsimp [m]; omega
  have dense : (1/256:ℝ)*((parameters m).card:ℝ)^2 ≤ (queries m).card := by
    rw [parameters_card,queries_card]
    push_cast
    nlinarith
  obtain ⟨B,U,hB,_,cardB,cardU,ex,minimum⟩ :=
    OMA.DualCore.extract (1/256) (by norm_num) (parameters m) (queries m)
      hpos (fun _ hq => each_exactly_four m hq) dense
  rw [parameters_card] at cardB
  push_cast at cardB
  have many : (N:ℝ) ≤ (B.card:ℝ) := by dsimp [m] at cardB; push_cast at cardB; linarith
  refine ⟨B,U, by exact_mod_cast many, fun q => ?_,ex,?_,?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hB)).trans (all_at_most_four m q)
  · norm_num at minimum ⊢
    exact minimum
  · norm_num at cardU ⊢
    exact cardU

end Erdos101Vertical

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro sparse
  obtain ⟨N, bound⟩ := sparse (1/512) (by norm_num)
  obtain ⟨B,U,large,cap,four,degree,dense⟩ := Erdos101Vertical.arbitrarily_large_dense_cores N
  exact (not_lt_of_ge dense) (bound B U large cap four degree)
