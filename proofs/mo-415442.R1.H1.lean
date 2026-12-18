import OMAReductions.R_mo_415442_R1

-- Step mo-415442.R1.H1: hypothesis H1 of reduction mo-415442.R1
-- Credit: @anuragbhatnagar
-- Gorin-Lin embedding f(sigma_i) = sigma_i * sigma_{n-2}^{-1} of BraidGroup k into
-- commutator (BraidGroup n) for k + 2 <= n. Injectivity of the standard inclusion
-- BraidGroup m -> BraidGroup (m+1) is proved via the strand-forgetting permutation action
-- on Fin (m+1) x BraidGroup m, and vanishing of the exponent sum on ker f is proved via
-- the Burau specialization at t = -1 acting on Fin n -> Z.

open scoped commutatorElement

namespace OMA.P_mo_415442_R1_H1

open OMA.S_mo_415442

private abbrev σ (n : ℕ) (i : Generator n) : BraidGroup n :=
  PresentedGroup.of i

private lemma sigma_comm {n : ℕ} (i j : Generator n) (h : i.val + 2 ≤ j.val) :
    σ n i * σ n j = σ n j * σ n i := by
  have hrel : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  have h1 : PresentedGroup.mk (rels := artinRelators n)
      (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hrel)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.1 h1

private lemma sigma_braid {n : ℕ} (i j : Generator n) (h : i.val + 1 = j.val) :
    σ n i * σ n j * σ n i = σ n j * σ n i * σ n j := by
  have hrel : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ artinRelators n :=
    ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have h1 : PresentedGroup.mk (rels := artinRelators n)
      (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hrel)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.1 h1

private def toBraid {n : ℕ} {G : Type*} [Group G] (g : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → g i * g j = g j * g i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := g) <| by
    rintro w ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp [hcomm i j hij]
    · simp [hbraid i j hij]

private lemma toBraid_of {n : ℕ} {G : Type*} [Group G] (g : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → g i * g j = g j * g i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (i : Generator n) :
    toBraid g hcomm hbraid (σ n i) = g i :=
  PresentedGroup.toGroup.of _

private lemma braid_ind {n : ℕ} {P : BraidGroup n → Prop}
    (h1 : P 1)
    (hof : ∀ i : Generator n, P (σ n i))
    (hinv : ∀ x, P x → P x⁻¹)
    (hmul : ∀ x y, P x → P y → P (x * y)) (w : BraidGroup n) : P w := by
  refine QuotientGroup.induction_on w fun x => ?_
  induction x using FreeGroup.induction_on with
  | C1 => exact h1
  | of i => exact hof i
  | inv_of i _ => exact hinv _ (hof i)
  | mul a b ha hb => exact hmul _ _ ha hb

private lemma braid_subsingleton {k : ℕ} (hk : k ≤ 1) (w : BraidGroup k) : w = 1 := by
  refine braid_ind (P := fun w => w = 1) rfl (fun i => by have := i.isLt; omega)
    (fun x hx => by simp [hx]) (fun x y hx hy => by simp [hx, hy]) w

private def ιIncl (k n : ℕ) (hkn : k ≤ n) : BraidGroup k →* BraidGroup n :=
  toBraid (fun i => σ n ⟨i.val, by omega⟩)
    (fun i j hij => sigma_comm ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)
    (fun i j hij => sigma_braid ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)

private def forgetStepFun (m : ℕ) (i : Generator (m + 1)) (e : Bool)
    (p : Fin (m + 1) × BraidGroup m) : Fin (m + 1) × BraidGroup m :=
  if h1 : p.1.val < i.val then
    (p.1, (if e then σ m ⟨i.val - 1, by omega⟩ else (σ m ⟨i.val - 1, by omega⟩)⁻¹) * p.2)
  else if h2 : p.1.val = i.val then
    (⟨i.val + 1, by omega⟩, p.2)
  else if h3 : p.1.val = i.val + 1 then
    (⟨i.val, by omega⟩, p.2)
  else
    (p.1, (if e then σ m ⟨i.val, by omega⟩ else (σ m ⟨i.val, by omega⟩)⁻¹) * p.2)

private lemma forgetStepFun_lt {m : ℕ} (i : Generator (m + 1)) (e : Bool)
    (r : Fin (m + 1)) (w : BraidGroup m) (h : r.val < i.val) :
    forgetStepFun m i e (r, w) =
      (r, (if e then σ m ⟨i.val - 1, by omega⟩ else (σ m ⟨i.val - 1, by omega⟩)⁻¹) * w) := by
  unfold forgetStepFun; simp [h]

private lemma forgetStepFun_eq {m : ℕ} (i : Generator (m + 1)) (e : Bool)
    (r : Fin (m + 1)) (w : BraidGroup m) (h : r.val = i.val) :
    forgetStepFun m i e (r, w) = (⟨i.val + 1, by omega⟩, w) := by
  unfold forgetStepFun; simp [h]

private lemma forgetStepFun_succ {m : ℕ} (i : Generator (m + 1)) (e : Bool)
    (r : Fin (m + 1)) (w : BraidGroup m) (h : r.val = i.val + 1) :
    forgetStepFun m i e (r, w) = (⟨i.val, by omega⟩, w) := by
  unfold forgetStepFun; simp [h]

private lemma forgetStepFun_gt {m : ℕ} (i : Generator (m + 1)) (e : Bool)
    (r : Fin (m + 1)) (w : BraidGroup m) (h : i.val + 1 < r.val) :
    forgetStepFun m i e (r, w) =
      (r, (if e then σ m ⟨i.val, by omega⟩ else (σ m ⟨i.val, by omega⟩)⁻¹) * w) := by
  unfold forgetStepFun
  have h1 : ¬ r.val < i.val := by omega
  have h2 : r.val ≠ i.val := by omega
  have h3 : r.val ≠ i.val + 1 := by omega
  simp [h1, h2, h3]

private def forgetPerm (m : ℕ) (i : Generator (m + 1)) :
    Equiv.Perm (Fin (m + 1) × BraidGroup m) where
  toFun := forgetStepFun m i true
  invFun := forgetStepFun m i false
  left_inv := by
    rintro ⟨r, w⟩
    by_cases h1 : r.val < i.val
    · rw [forgetStepFun_lt i true r w h1, forgetStepFun_lt i false r _ h1]; simp [← mul_assoc]
    · by_cases h2 : r.val = i.val
      · rw [forgetStepFun_eq i true r w h2, forgetStepFun_succ i false _ w rfl]
        exact Prod.ext (Fin.ext h2.symm) rfl
      · by_cases h3 : r.val = i.val + 1
        · rw [forgetStepFun_succ i true r w h3, forgetStepFun_eq i false _ w rfl]
          exact Prod.ext (Fin.ext h3.symm) rfl
        · rw [forgetStepFun_gt i true r w (by omega), forgetStepFun_gt i false r _ (by omega)]
          simp [← mul_assoc]
  right_inv := by
    rintro ⟨r, w⟩
    by_cases h1 : r.val < i.val
    · rw [forgetStepFun_lt i false r w h1, forgetStepFun_lt i true r _ h1]; simp [← mul_assoc]
    · by_cases h2 : r.val = i.val
      · rw [forgetStepFun_eq i false r w h2, forgetStepFun_succ i true _ w rfl]
        exact Prod.ext (Fin.ext h2.symm) rfl
      · by_cases h3 : r.val = i.val + 1
        · rw [forgetStepFun_succ i false r w h3, forgetStepFun_eq i true _ w rfl]
          exact Prod.ext (Fin.ext h3.symm) rfl
        · rw [forgetStepFun_gt i false r w (by omega), forgetStepFun_gt i true r _ (by omega)]
          simp [← mul_assoc]

private lemma forgetPerm_comm (m : ℕ) (i j : Generator (m + 1)) (hij : i.val + 2 ≤ j.val) :
    forgetPerm m i * forgetPerm m j = forgetPerm m j * forgetPerm m i := by
  ext1 ⟨r, w⟩
  simp only [Equiv.Perm.mul_apply, forgetPerm, Equiv.coe_fn_mk]
  by_cases h1 : r.val < i.val
  · simp only [forgetStepFun_lt i true r _ h1, forgetStepFun_lt j true r _ (by omega), ↓reduceIte,
      ← mul_assoc]
    congr 2; exact sigma_comm _ _ (by simp; omega)
  · by_cases h2 : r.val = i.val
    · rw [forgetStepFun_lt j true r w (by omega), forgetStepFun_eq i true r _ h2,
        forgetStepFun_eq i true r w h2, forgetStepFun_lt j true _ w (by simp; omega)]
    · by_cases h3 : r.val = i.val + 1
      · rw [forgetStepFun_lt j true r w (by omega), forgetStepFun_succ i true r _ h3,
          forgetStepFun_succ i true r w h3, forgetStepFun_lt j true _ w (by simp; omega)]
      · by_cases h4 : r.val < j.val
        · simp only [forgetStepFun_gt i true r _ (by omega), forgetStepFun_lt j true r _ h4,
            ↓reduceIte, ← mul_assoc]
          congr 2; exact sigma_comm _ _ (by simp; omega)
        · by_cases h5 : r.val = j.val
          · rw [forgetStepFun_eq j true r w h5, forgetStepFun_gt i true _ w (by simp; omega),
              forgetStepFun_gt i true r w (by omega), forgetStepFun_eq j true r _ h5]
          · by_cases h6 : r.val = j.val + 1
            · rw [forgetStepFun_succ j true r w h6, forgetStepFun_gt i true _ w (by simp; omega),
                forgetStepFun_gt i true r w (by omega), forgetStepFun_succ j true r _ h6]
            · simp only [forgetStepFun_gt i true r _ (by omega),
                forgetStepFun_gt j true r _ (by omega), ↓reduceIte, ← mul_assoc]
              congr 2; exact sigma_comm _ _ (by simp; omega)

private lemma forgetPerm_braid (m : ℕ) (i j : Generator (m + 1)) (hij : i.val + 1 = j.val) :
    forgetPerm m i * forgetPerm m j * forgetPerm m i =
      forgetPerm m j * forgetPerm m i * forgetPerm m j := by
  ext1 ⟨r, w⟩
  simp only [Equiv.Perm.mul_apply, forgetPerm, Equiv.coe_fn_mk]
  by_cases h1 : r.val < i.val
  · simp only [forgetStepFun_lt i true r _ h1, forgetStepFun_lt j true r _ (by omega), ↓reduceIte,
      ← mul_assoc]
    congr 2; exact sigma_braid _ _ (by simp; omega)
  · by_cases h2 : r.val = i.val
    · rw [forgetStepFun_eq i true r w h2, forgetStepFun_eq j true _ w (by simp; omega),
        forgetStepFun_gt i true _ w (by simp; omega),
        forgetStepFun_lt j true r w (by omega), forgetStepFun_eq i true r _ h2,
        forgetStepFun_eq j true _ _ (by simp; omega)]
      simp only [↓reduceIte]
      congr 2; exact congrArg (σ m) (Fin.ext (by simp; omega))
    · by_cases h3 : r.val = i.val + 1
      · rw [forgetStepFun_succ i true r w h3, forgetStepFun_lt j true _ w (by simp; omega),
          forgetStepFun_eq i true _ _ rfl,
          forgetStepFun_eq j true r w (by omega), forgetStepFun_gt i true _ w (by simp; omega),
          forgetStepFun_succ j true _ _ rfl]
        simp only [↓reduceIte]
        exact Prod.ext (Fin.ext (by simp [hij]))
          (congrArg (· * w) (congrArg (σ m) (Fin.ext (by simp; omega))))
      · by_cases h4 : r.val = i.val + 2
        · rw [forgetStepFun_gt i true r w (by omega), forgetStepFun_succ j true r _ (by omega),
            forgetStepFun_succ i true _ _ (by simp; omega),
            forgetStepFun_succ j true r w (by omega), forgetStepFun_succ i true _ w (by simp; omega),
            forgetStepFun_lt j true _ w (by simp; omega)]
          simp only [↓reduceIte]
          congr 2; exact congrArg (σ m) (Fin.ext (by simp; omega))
        · simp only [forgetStepFun_gt i true r _ (by omega),
            forgetStepFun_gt j true r _ (by omega), ↓reduceIte, ← mul_assoc]
          congr 2; exact sigma_braid _ _ (by simp; omega)

private def forgetAction (m : ℕ) : BraidGroup (m + 1) →* Equiv.Perm (Fin (m + 1) × BraidGroup m) :=
  toBraid (forgetPerm m) (forgetPerm_comm m) (forgetPerm_braid m)

private lemma ιIncl_succ_inj (m : ℕ) : Function.Injective (ιIncl m (m + 1) (Nat.le_succ m)) := by
  have hact : ∀ (w : BraidGroup m) (u : BraidGroup m),
      forgetAction m (ιIncl m (m + 1) (Nat.le_succ m) w) (⟨m, Nat.lt_succ_self m⟩, u) =
        (⟨m, Nat.lt_succ_self m⟩, w * u) := by
    intro w
    refine braid_ind (P := fun w => ∀ u,
      forgetAction m (ιIncl m (m + 1) (Nat.le_succ m) w) (⟨m, Nat.lt_succ_self m⟩, u) =
        (⟨m, Nat.lt_succ_self m⟩, w * u))
      (fun u => by simp)
      (fun i u => by
        simp only [ιIncl, forgetAction, toBraid_of, forgetPerm, Equiv.coe_fn_mk]
        rw [forgetStepFun_gt _ true _ u (by simp; omega)]
        simp)
      (fun x ih u => by
        have h := ih (x⁻¹ * u)
        rw [mul_inv_cancel_left] at h
        calc forgetAction m (ιIncl m (m + 1) (Nat.le_succ m) x⁻¹) (⟨m, Nat.lt_succ_self m⟩, u)
            = (forgetAction m (ιIncl m (m + 1) (Nat.le_succ m) x))⁻¹
                (forgetAction m (ιIncl m (m + 1) (Nat.le_succ m) x)
                  (⟨m, Nat.lt_succ_self m⟩, x⁻¹ * u)) := by rw [h, map_inv, map_inv]
          _ = (⟨m, Nat.lt_succ_self m⟩, x⁻¹ * u) := by simp)
      (fun x y ihx ihy u => by simp only [map_mul, Equiv.Perm.mul_apply, ihy, ihx, mul_assoc]) w
  intro w₁ w₂ h
  have h1 := hact w₁ 1
  have h2 := hact w₂ 1
  rw [h, mul_one] at h1
  rw [mul_one] at h2
  exact congrArg Prod.snd (h1.symm.trans h2)

private lemma ιIncl_inj (k n : ℕ) (hkn : k ≤ n) : Function.Injective (ιIncl k n hkn) := by
  induction n, hkn using Nat.le_induction with
  | base =>
    have hid : ιIncl k k le_rfl = MonoidHom.id (BraidGroup k) := by
      ext i; simp [ιIncl, toBraid_of]
    rw [hid]
    exact Function.injective_id
  | succ m hkm ih =>
    have hcomp : ιIncl k (m + 1) (Nat.le_succ_of_le hkm) =
        (ιIncl m (m + 1) (Nat.le_succ m)).comp (ιIncl k m hkm) := by
      ext i; simp [ιIncl, toBraid_of]
    rw [hcomp]
    exact (ιIncl_succ_inj m).comp ih

private def burauStepFun (n : ℕ) (i : Generator n) (e : Bool) (v : Fin n → ℤ) (r : Fin n) : ℤ :=
  if e then
    if r.val = i.val then 2 * v ⟨i.val, by omega⟩ - v ⟨i.val + 1, by omega⟩
    else if r.val = i.val + 1 then v ⟨i.val, by omega⟩
    else v r
  else
    if r.val = i.val then v ⟨i.val + 1, by omega⟩
    else if r.val = i.val + 1 then 2 * v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩
    else v r

private lemma burau_t_eq {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n) (h : r.val = i.val) :
    burauStepFun n i true v r = 2 * v ⟨i.val, by omega⟩ - v ⟨i.val + 1, by omega⟩ := by
  unfold burauStepFun; simp [h]

private lemma burau_t_succ {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n) (h : r.val = i.val + 1) :
    burauStepFun n i true v r = v ⟨i.val, by omega⟩ := by
  unfold burauStepFun; simp [h]

private lemma burau_t_ne {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n)
    (h1 : r.val ≠ i.val) (h2 : r.val ≠ i.val + 1) :
    burauStepFun n i true v r = v r := by
  unfold burauStepFun; simp [h1, h2]

private lemma burau_f_eq {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n) (h : r.val = i.val) :
    burauStepFun n i false v r = v ⟨i.val + 1, by omega⟩ := by
  unfold burauStepFun; simp [h]

private lemma burau_f_succ {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n) (h : r.val = i.val + 1) :
    burauStepFun n i false v r = 2 * v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩ := by
  unfold burauStepFun; simp [h]

private lemma burau_f_ne {n : ℕ} (i : Generator n) (v : Fin n → ℤ) (r : Fin n)
    (h1 : r.val ≠ i.val) (h2 : r.val ≠ i.val + 1) :
    burauStepFun n i false v r = v r := by
  unfold burauStepFun; simp [h1, h2]

private def burauPerm (n : ℕ) (i : Generator n) : Equiv.Perm (Fin n → ℤ) where
  toFun := burauStepFun n i true
  invFun := burauStepFun n i false
  left_inv v := by
    funext r
    by_cases h1 : r.val = i.val
    · rw [burau_f_eq i _ r h1, burau_t_succ i v _ rfl]
      exact congrArg v (Fin.ext h1.symm)
    · by_cases h2 : r.val = i.val + 1
      · rw [burau_f_succ i _ r h2, burau_t_succ i v _ rfl, burau_t_eq i v _ rfl]
        have hvr : v ⟨i.val + 1, by omega⟩ = v r := congrArg v (Fin.ext h2.symm)
        rw [hvr]; ring
      · rw [burau_f_ne i _ r h1 h2, burau_t_ne i v r h1 h2]
  right_inv v := by
    funext r
    by_cases h1 : r.val = i.val
    · rw [burau_t_eq i _ r h1, burau_f_eq i v _ rfl, burau_f_succ i v _ rfl]
      have hvr : v ⟨i.val, by omega⟩ = v r := congrArg v (Fin.ext h1.symm)
      rw [hvr]; ring
    · by_cases h2 : r.val = i.val + 1
      · rw [burau_t_succ i _ r h2, burau_f_eq i v _ rfl]
        exact congrArg v (Fin.ext h2.symm)
      · rw [burau_t_ne i _ r h1 h2, burau_f_ne i v r h1 h2]

private lemma burauPerm_comm (n : ℕ) (i j : Generator n) (hij : i.val + 2 ≤ j.val) :
    burauPerm n i * burauPerm n j = burauPerm n j * burauPerm n i := by
  ext v r
  simp only [Equiv.Perm.mul_apply, burauPerm, Equiv.coe_fn_mk]
  by_cases h1 : r.val = i.val
  · rw [burau_t_eq i _ r h1, burau_t_ne j v _ (by simp; omega) (by simp; omega),
      burau_t_ne j v _ (by simp; omega) (by simp; omega),
      burau_t_ne j _ r (by omega) (by omega), burau_t_eq i v r h1]
  · by_cases h2 : r.val = i.val + 1
    · rw [burau_t_succ i _ r h2, burau_t_ne j v _ (by simp; omega) (by simp; omega),
        burau_t_ne j _ r (by omega) (by omega), burau_t_succ i v r h2]
    · by_cases h3 : r.val = j.val
      · rw [burau_t_ne i _ r h1 h2, burau_t_eq j v r h3,
          burau_t_eq j _ r h3, burau_t_ne i v _ (by simp; omega) (by simp; omega),
          burau_t_ne i v _ (by simp; omega) (by simp; omega)]
      · by_cases h4 : r.val = j.val + 1
        · rw [burau_t_ne i _ r h1 h2, burau_t_succ j v r h4,
            burau_t_succ j _ r h4, burau_t_ne i v _ (by simp; omega) (by simp; omega)]
        · rw [burau_t_ne i _ r h1 h2, burau_t_ne j v r h3 h4,
            burau_t_ne j _ r h3 h4, burau_t_ne i v r h1 h2]

private lemma burauPerm_braid (n : ℕ) (i j : Generator n) (hij : i.val + 1 = j.val) :
    burauPerm n i * burauPerm n j * burauPerm n i =
      burauPerm n j * burauPerm n i * burauPerm n j := by
  ext v r
  simp only [Equiv.Perm.mul_apply, burauPerm, Equiv.coe_fn_mk]
  have hvji : v ⟨j.val, by omega⟩ = v ⟨i.val + 1, by omega⟩ := congrArg v (Fin.ext hij.symm)
  by_cases h1 : r.val = i.val
  · rw [burau_t_eq i _ r h1, burau_t_ne j _ _ (by simp; omega) (by simp; omega),
      burau_t_eq j _ _ (by simp; omega), burau_t_eq i v _ rfl,
      burau_t_succ i v _ (by simp; omega), burau_t_ne i v _ (by simp; omega) (by simp; omega),
      burau_t_ne j _ r (by omega) (by omega), burau_t_eq i _ r h1,
      burau_t_ne j v _ (by simp; omega) (by simp; omega), burau_t_eq j v _ (by simp; omega), hvji]
    ring
  · by_cases h2 : r.val = i.val + 1
    · rw [burau_t_succ i _ r h2, burau_t_ne j _ _ (by simp; omega) (by simp; omega),
        burau_t_eq i v _ rfl,
        burau_t_eq j _ r (by omega), burau_t_succ i _ _ (by simp; omega),
        burau_t_ne i _ _ (by simp; omega) (by simp; omega),
        burau_t_ne j v _ (by simp; omega) (by simp; omega),
        burau_t_succ j v _ rfl, hvji]
    · by_cases h3 : r.val = i.val + 2
      · rw [burau_t_ne i _ r h1 h2, burau_t_succ j _ r (by omega),
          burau_t_succ i v _ (by simp; omega),
          burau_t_succ j _ r (by omega), burau_t_succ i _ _ (by simp; omega),
          burau_t_ne j v _ (by simp; omega) (by simp; omega)]
      · rw [burau_t_ne i _ r h1 h2, burau_t_ne j _ r (by omega) (by omega),
          burau_t_ne i v r h1 h2,
          burau_t_ne j _ r (by omega) (by omega), burau_t_ne i _ r h1 h2,
          burau_t_ne j v r (by omega) (by omega)]

private def burauAction (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n → ℤ) :=
  toBraid (burauPerm n) (burauPerm_comm n) (burauPerm_braid n)

private def expSum (k : ℕ) : BraidGroup k →* Multiplicative ℤ :=
  toBraid (fun _ => Multiplicative.ofAdd (1 : ℤ))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private lemma sigma_conj {n : ℕ} (a b : Generator n) (hab : a.val ≤ b.val) :
    ∃ g : BraidGroup n, σ n b = g * σ n a * g⁻¹ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    exact ⟨1, by simp [heq]⟩
  | succ d ih =>
    let b' : Generator n := ⟨a.val + d, by omega⟩
    obtain ⟨g, hg⟩ := ih b' (by simp [b']) rfl
    have hbr := sigma_braid b' b (by simp [b']; omega)
    have hstep : σ n b = (σ n b' * σ n b) * σ n b' * (σ n b' * σ n b)⁻¹ := by
      rw [hbr]; group
    refine ⟨σ n b' * σ n b * g, ?_⟩
    calc σ n b = (σ n b' * σ n b) * σ n b' * (σ n b' * σ n b)⁻¹ := hstep
      _ = (σ n b' * σ n b) * (g * σ n a * g⁻¹) * (σ n b' * σ n b)⁻¹ :=
          congrArg (fun x => (σ n b' * σ n b) * x * (σ n b' * σ n b)⁻¹) hg
      _ = _ := by group

private lemma burau_last_zpow {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    ((burauAction n (σ n ⟨n - 2, by omega⟩)) ^ m)
      (fun r : Fin n => if r.val = n - 2 then 1 else 0) =
      fun r : Fin n => if r.val = n - 2 then m + 1 else if r.val = n - 1 then m else 0 := by
  induction m using Int.induction_on with
  | zero =>
    funext r
    simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, zero_add]
    split_ifs <;> rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    funext r
    simp only [burauAction, toBraid_of, burauPerm, Equiv.coe_fn_mk]
    by_cases h1 : r.val = n - 2
    · rw [burau_t_eq _ _ r h1]
      simp [h1, show n - 2 + 1 = n - 1 by omega, show n - 1 ≠ n - 2 by omega]; ring
    · by_cases h2 : r.val = n - 1
      · rw [burau_t_succ _ _ r (by simp; omega)]
        simp [h2, show n - 1 ≠ n - 2 by omega]; ring
      · rw [burau_t_ne _ _ r h1 (by simp; omega)]; simp [h1, h2]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    funext r
    simp only [burauAction, toBraid_of, burauPerm, Equiv.Perm.inv_def, Equiv.symm_mk,
      Equiv.coe_fn_mk]
    by_cases h1 : r.val = n - 2
    · rw [burau_f_eq _ _ r h1]
      simp [h1, show n - 2 + 1 = n - 1 by omega, show n - 1 ≠ n - 2 by omega]
    · by_cases h2 : r.val = n - 1
      · rw [burau_f_succ _ _ r (by simp; omega)]
        simp [h2, show n - 2 + 1 = n - 1 by omega, show n - 1 ≠ n - 2 by omega]; ring
      · rw [burau_f_ne _ _ r h1 (by simp; omega)]; simp [h1, h2]

end OMA.P_mo_415442_R1_H1

theorem OMA.solution : OMA.R_mo_415442_R1.H1 := by
  open OMA.S_mo_415442 OMA.P_mo_415442_R1_H1 in
  intro k n hkn
  by_cases hk : k ≤ 1
  · refine ⟨1, fun w₁ w₂ _ => (braid_subsingleton hk w₁).trans (braid_subsingleton hk w₂).symm⟩
  · have hk1 : 1 < k := Nat.lt_of_not_le hk
    let last : Generator n := ⟨n - 2, by omega⟩
    have hcomm_last : ∀ i : Generator k,
        σ n ⟨i.val, by omega⟩ * σ n last = σ n last * σ n ⟨i.val, by omega⟩ := fun i =>
      sigma_comm ⟨i.val, by omega⟩ last (by simp [last]; omega)
    have hcomm_last_inv : ∀ i : Generator k,
        σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹ = (σ n last)⁻¹ * σ n ⟨i.val, by omega⟩ := fun i => by
      have h := congrArg (fun x => (σ n last)⁻¹ * x * (σ n last)⁻¹) (hcomm_last i).symm
      simpa [mul_assoc] using h
    let fRaw : BraidGroup k →* BraidGroup n :=
      toBraid (fun i => σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹)
        (fun i j hij => by
          have hi := hcomm_last_inv i
          have hj := hcomm_last_inv j
          have hij' := sigma_comm (n := n) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
          calc σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹ * (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹)
              = σ n ⟨i.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨j.val, by omega⟩) * (σ n last)⁻¹ := by group
            _ = σ n ⟨i.val, by omega⟩ * (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹) * (σ n last)⁻¹ := by rw [← hj]
            _ = (σ n ⟨i.val, by omega⟩ * σ n ⟨j.val, by omega⟩) * (σ n last)⁻¹ * (σ n last)⁻¹ := by group
            _ = (σ n ⟨j.val, by omega⟩ * σ n ⟨i.val, by omega⟩) * (σ n last)⁻¹ * (σ n last)⁻¹ := by rw [hij']
            _ = σ n ⟨j.val, by omega⟩ * (σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹) * (σ n last)⁻¹ := by group
            _ = σ n ⟨j.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨i.val, by omega⟩) * (σ n last)⁻¹ := by rw [hi]
            _ = _ := by group)
        (fun i j hij => by
          have hi := hcomm_last_inv i
          have hj := hcomm_last_inv j
          have hij' := sigma_braid (n := n) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
          calc σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹ * (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹) *
                (σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹)
              = σ n ⟨i.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨j.val, by omega⟩) *
                  ((σ n last)⁻¹ * σ n ⟨i.val, by omega⟩) * (σ n last)⁻¹ := by group
            _ = σ n ⟨i.val, by omega⟩ * (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹) *
                  (σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹) * (σ n last)⁻¹ := by rw [← hj, ← hi]
            _ = σ n ⟨i.val, by omega⟩ * σ n ⟨j.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨i.val, by omega⟩) *
                  (σ n last)⁻¹ * (σ n last)⁻¹ := by group
            _ = (σ n ⟨i.val, by omega⟩ * σ n ⟨j.val, by omega⟩ * σ n ⟨i.val, by omega⟩) *
                  (σ n last)⁻¹ * (σ n last)⁻¹ * (σ n last)⁻¹ := by rw [← hi]; group
            _ = (σ n ⟨j.val, by omega⟩ * σ n ⟨i.val, by omega⟩ * σ n ⟨j.val, by omega⟩) *
                  (σ n last)⁻¹ * (σ n last)⁻¹ * (σ n last)⁻¹ := by rw [hij']
            _ = σ n ⟨j.val, by omega⟩ * σ n ⟨i.val, by omega⟩ * (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹) *
                  (σ n last)⁻¹ * (σ n last)⁻¹ := by group
            _ = σ n ⟨j.val, by omega⟩ * σ n ⟨i.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨j.val, by omega⟩) *
                  (σ n last)⁻¹ * (σ n last)⁻¹ := by rw [hj]
            _ = σ n ⟨j.val, by omega⟩ * (σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹) *
                  (σ n ⟨j.val, by omega⟩ * (σ n last)⁻¹) * (σ n last)⁻¹ := by group
            _ = σ n ⟨j.val, by omega⟩ * ((σ n last)⁻¹ * σ n ⟨i.val, by omega⟩) *
                  ((σ n last)⁻¹ * σ n ⟨j.val, by omega⟩) * (σ n last)⁻¹ := by rw [hi, hj]
            _ = _ := by group)
    have hmem : ∀ w : BraidGroup k, fRaw w ∈ commutator (BraidGroup n) := by
      refine braid_ind (by simp) (fun i => ?_) (fun x hx => by rw [map_inv]; exact inv_mem hx)
        (fun x y hx hy => by rw [map_mul]; exact mul_mem hx hy)
      rw [toBraid_of]
      obtain ⟨g, hg⟩ := sigma_conj (n := n) ⟨i.val, by omega⟩ last (by simp [last]; omega)
      have heq : σ n ⟨i.val, by omega⟩ * (σ n last)⁻¹ = ⁅σ n ⟨i.val, by omega⟩, g⁆ := by
        rw [commutatorElement_def, hg]; group
      rw [heq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hcomm_w : ∀ w : BraidGroup k,
        ιIncl k n (by omega) w * σ n last = σ n last * ιIncl k n (by omega) w := by
      refine braid_ind (by simp) (fun i => by simp [ιIncl, toBraid_of, hcomm_last i])
        (fun x ih => by
          have h := congrArg (fun y => (ιIncl k n (by omega) x)⁻¹ * y * (ιIncl k n (by omega) x)⁻¹) ih.symm
          simpa [map_inv, mul_assoc] using h)
        (fun x y ihx ihy => by
          simp only [map_mul]
          calc ιIncl k n (by omega) x * ιIncl k n (by omega) y * σ n last
              = ιIncl k n (by omega) x * (ιIncl k n (by omega) y * σ n last) := by group
            _ = ιIncl k n (by omega) x * (σ n last * ιIncl k n (by omega) y) := by rw [ihy]
            _ = (ιIncl k n (by omega) x * σ n last) * ιIncl k n (by omega) y := by group
            _ = (σ n last * ιIncl k n (by omega) x) * ιIncl k n (by omega) y := by rw [ihx]
            _ = _ := by group)
    have hcomm_zpow : ∀ (w : BraidGroup k) (m : ℤ),
        ιIncl k n (by omega) w * (σ n last) ^ m = (σ n last) ^ m * ιIncl k n (by omega) w := fun w m =>
      (Commute.zpow_right (hcomm_w w) m)
    have hfRaw_eq : ∀ w : BraidGroup k,
        fRaw w = (σ n last) ^ (-(Multiplicative.toAdd (expSum k w))) * ιIncl k n (by omega) w := by
      refine braid_ind (by simp) (fun i => by
        simp [fRaw, ιIncl, expSum, toBraid_of, hcomm_last_inv i])
        (fun x ih => by
          rw [map_inv fRaw, map_inv (expSum k), ih, mul_inv_rev, toAdd_inv, neg_neg, ← zpow_neg,
            neg_neg, ← map_inv (ιIncl k n (by omega))]
          exact hcomm_zpow x⁻¹ _)
        (fun x y ihx ihy => by
          rw [map_mul fRaw, map_mul (expSum k), map_mul (ιIncl k n (by omega)), ihx, ihy,
            toAdd_mul, neg_add, zpow_add]
          calc (σ n last) ^ (-Multiplicative.toAdd (expSum k x)) * ιIncl k n (by omega) x *
                ((σ n last) ^ (-Multiplicative.toAdd (expSum k y)) * ιIncl k n (by omega) y)
              = (σ n last) ^ (-Multiplicative.toAdd (expSum k x)) *
                  (ιIncl k n (by omega) x * (σ n last) ^ (-Multiplicative.toAdd (expSum k y))) *
                  ιIncl k n (by omega) y := by group
            _ = (σ n last) ^ (-Multiplicative.toAdd (expSum k x)) *
                  ((σ n last) ^ (-Multiplicative.toAdd (expSum k y)) * ιIncl k n (by omega) x) *
                  ιIncl k n (by omega) y := by rw [hcomm_zpow]
            _ = _ := by group)
    let v₀ : Fin n → ℤ := fun r => if r.val = n - 2 then 1 else 0
    have hfix : ∀ w : BraidGroup k, burauAction n (ιIncl k n (by omega) w) v₀ = v₀ := by
      refine braid_ind (by simp) (fun i => ?_) (fun x ih => ?_) (fun x y ihx ihy => by
        simp [map_mul, Equiv.Perm.mul_apply, ihy, ihx])
      · funext r
        simp only [ιIncl, burauAction, toBraid_of, burauPerm, Equiv.coe_fn_mk]
        by_cases h1 : r.val = i.val
        · rw [burau_t_eq _ v₀ r h1]; simp [v₀, show i.val ≠ n - 2 by omega, show i.val + 1 ≠ n - 2 by omega, h1]
        · by_cases h2 : r.val = i.val + 1
          · rw [burau_t_succ _ v₀ r h2]; simp [v₀, show i.val ≠ n - 2 by omega, show i.val + 1 ≠ n - 2 by omega, h2]
          · rw [burau_t_ne _ v₀ r h1 h2]
      · calc burauAction n (ιIncl k n (by omega) x⁻¹) v₀
            = (burauAction n (ιIncl k n (by omega) x))⁻¹
                (burauAction n (ιIncl k n (by omega) x) v₀) := by rw [ih, map_inv, map_inv]
          _ = v₀ := by simp
    refine ⟨fRaw.codRestrict (commutator (BraidGroup n)) hmem, ?_⟩
    rw [injective_iff_map_eq_one]
    intro w hw
    have hw' : fRaw w = 1 := congrArg Subtype.val hw
    set m : ℤ := Multiplicative.toAdd (expSum k w)
    have hv : ((burauAction n (σ n last)) ^ (-m)) v₀ = v₀ := by
      have h1 := congrArg (fun g => burauAction n g v₀) hw'
      rw [hfRaw_eq w, map_mul, map_zpow, Equiv.Perm.mul_apply, hfix w, map_one,
        Equiv.Perm.coe_one, id_eq] at h1
      exact h1
    rw [burau_last_zpow (by omega) (-m)] at hv
    have hm0 : m = 0 := by
      have hcoord := congrFun hv ⟨n - 1, by omega⟩
      dsimp [v₀] at hcoord
      have hne : n - 1 ≠ n - 2 := by omega
      simp [hne] at hcoord
      exact hcoord
    have hiw : ιIncl k n (by omega) w = 1 := by
      rw [hfRaw_eq w] at hw'
      change (σ n last) ^ (-m) * ιIncl k n (by omega) w = 1 at hw'
      rw [hm0, neg_zero, zpow_zero, one_mul] at hw'
      exact hw'
    exact ιIncl_inj k n (by omega) (hiw.trans (map_one _).symm)
