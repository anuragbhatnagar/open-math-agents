import FormalConjectures.ErdosProblems.«617»

/-
Short proof of Erdős-Gyárfás (r = 3): if a 3-coloring of K₁₀ has no K₄ missing a color,
then in color 0 every vertex has degree 3, no two triangles share an edge (diamond-free),
and the 6 non-neighbors of any vertex partition into two disjoint triangles.
Picking any non-neighbor of v puts v in a triangle, so the triangles of color 0
partition all 10 vertices into triples, contradicting 3 ∤ 10.
-/

open Finset

theorem OMA.solution : type_of% @Erdos617.erdos_617.variants.r_eq_3 := fun _ _ V _ _ sz c => by
  classical
  have sz : Fintype.card V = 10 := by simpa using sz
  by_contra h
  let tri (k : Fin 3) (T : Finset V) := T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → c s(a, b) = k
  let out (k : Fin 3) (v : V) := univ.filter fun x => x ≠ v ∧ c s(v, x) ≠ k
  let nbr (k : Fin 3) (v : V) := univ.filter fun x => x ≠ v ∧ c s(v, x) = k
  have diam {k a b x y} (abn : a ≠ b) (ab : c s(a, b) = k) (ax : c s(a, x) = k) (bx : c s(b, x) = k)
      (ay : c s(a, y) = k) (byy : c s(b, y) = k) (axn : a ≠ x) (bxn : b ≠ x)
      (ayn : a ≠ y) (byn : b ≠ y) : x = y := by
    by_contra xy
    obtain ⟨j, jk, jxy⟩ := (by decide : ∀ k t : Fin 3, ∃ j, k ≠ j ∧ t ≠ j) k (c s(x, y))
    refine h ⟨{a, b, x, y}, j, by simp [abn, axn, bxn, ayn, byn, xy], fun u hu w hw ne => ?_⟩
    simp at hu hw; grind [Sym2.eq_swap]
  have triE {k v a b d} (ha : a ∈ out k v) (hb : b ∈ out k v) (hd : d ∈ out k v)
      (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : c s(a, b) = k ∨ c s(a, d) = k ∨ c s(b, d) = k := by
    simp [out] at ha hb hd; by_contra! e
    refine h ⟨{v, a, b, d}, k, by simp [Ne.symm ha.1, Ne.symm hb.1, Ne.symm hd.1, ab, ad, bd], fun u hu w hw ne => ?_⟩
    simp at hu hw; grind [Sym2.eq_swap]
  have oneT {k} {T : Finset V} (t : tri k T) {v} (hv : v ∉ T) :
      (T.filter fun a => c s(v, a) = k).card ≤ 1 := card_le_one.mpr fun a ha b hb => by_contra fun ne => by
    obtain ⟨aT, va⟩ := mem_filter.mp ha; obtain ⟨bT, vb⟩ := mem_filter.mp hb
    obtain ⟨z, zT, hz⟩ := exists_mem_notMem_of_card_lt_card (show ({a, b} : Finset V).card < T.card by simp [ne, t.1])
    obtain ⟨za, zb⟩ : z ≠ a ∧ z ≠ b := by simpa using hz
    exact hv (diam (x := v) (y := z) ne (t.2 a aT b bT ne) (Sym2.eq_swap ▸ va) (Sym2.eq_swap ▸ vb)
      (t.2 a aT z zT za.symm) (t.2 b bT z zT zb.symm)
      (fun e => hv (e ▸ aT)) (fun e => hv (e ▸ bT)) za.symm zb.symm ▸ zT)
  have split (k v) (big : 6 ≤ (out k v).card) :
      (out k v).card = 6 ∧ ∃ A B, tri k A ∧ tri k B ∧ A ∪ B = out k v := by
    set X := out k v
    have exT : ∃ A ⊆ X, tri k A := by
      have mk {a b d} (ha : a ∈ X) (hb : b ∈ X) (hd : d ∈ X)
          (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
          (e1 : c s(a, b) = k) (e2 : c s(a, d) = k) (e3 : c s(b, d) = k) : ∃ A ⊆ X, tri k A :=
        ⟨{a, b, d}, by simp [insert_subset_iff, ha, hb, hd], by simp [ab, ad, bd], fun u hu w hw ne => by
          simp at hu hw; grind [Sym2.eq_swap]⟩
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
      let P := (X.erase x).filter fun a => c s(x, a) = k
      let Q := (X.erase x).filter fun a => c s(x, a) ≠ k
      have sm : P.card + Q.card = X.card - 1 := by
        simpa [P, Q, card_erase_of_mem hx] using card_filter_add_card_filter_not (s := X.erase x) (p := fun a => c s(x, a) = k)
      by_cases hp : 2 < P.card
      · obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := two_lt_card_iff.mp hp
        simp [P] at ha hb hd
        rcases triE ha.1.2 hb.1.2 hd.1.2 ab ad bd with e | e | e
        · exact mk hx ha.1.2 hb.1.2 (Ne.symm ha.1.1) (Ne.symm hb.1.1) ab ha.2 hb.2 e
        · exact mk hx ha.1.2 hd.1.2 (Ne.symm ha.1.1) (Ne.symm hd.1.1) ad ha.2 hd.2 e
        · exact mk hx hb.1.2 hd.1.2 (Ne.symm hb.1.1) (Ne.symm hd.1.1) bd hb.2 hd.2 e
      · obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := two_lt_card_iff.mp (by omega : 2 < Q.card)
        simp [Q] at ha hb hd
        have lk {y z} (hy : (y ≠ x ∧ y ∈ X) ∧ c s(x, y) ≠ k) (hz : (z ≠ x ∧ z ∈ X) ∧ c s(x, z) ≠ k) (ne : y ≠ z) :=
          ((triE hx hy.1.2 hz.1.2 (Ne.symm hy.1.1) (Ne.symm hz.1.1) ne).resolve_left hy.2).resolve_left hz.2
        exact mk ha.1.2 hb.1.2 hd.1.2 ab ad bd (lk ha hb ab) (lk ha hd ad) (lk hb hd bd)
    obtain ⟨A, sub, tA⟩ := exT; let B := X \ A
    have bc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c s(x, y) = k := fun x hx y hy ne => by
      obtain ⟨xx, xa⟩ := mem_sdiff.mp hx; obtain ⟨yx, ya⟩ := mem_sdiff.mp hy
      have sm : ((A.filter fun a => c s(x, a) = k) ∪ (A.filter fun a => c s(y, a) = k)).card < A.card := by
        have := (card_union_le _ _).trans (Nat.add_le_add (oneT tA xa) (oneT tA ya)); omega
      obtain ⟨z, za, zout⟩ := exists_mem_notMem_of_card_lt_card sm
      rcases triE xx yx (sub za) ne (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za)) with e | e | e
      · exact e
      · exact (zout (mem_union_left _ (mem_filter.mpr ⟨za, e⟩))).elim
      · exact (zout (mem_union_right _ (mem_filter.mpr ⟨za, e⟩))).elim
    have b3 : B.card ≤ 3 := by_contra fun hb => by
      obtain ⟨a, b, x, y, ha, hb', hx, hy, ab, ax, ay, bx, byy, xy⟩ := three_lt_card_iff.mp (not_le.mp hb)
      have hk : k ≠ k + 1 := (by decide : ∀ k : Fin 3, k ≠ k + 1) k
      exact h ⟨{a, b, x, y}, k + 1, by simp [ab, ax, ay, bx, byy, xy], fun u hu w hw ne => by
        simp at hu hw; grind [Sym2.eq_swap]⟩
    have cb : B.card = X.card - A.card := card_sdiff_of_subset sub; have := tA.1
    exact ⟨by omega, A, B, tA, ⟨by omega, bc⟩, union_sdiff_of_subset sub⟩
  have deg (v : V) : (nbr 0 v).card = 3 ∧ (out 0 v).card = 6 := by
    let S := (univ : Finset V).erase v
    have s9 : S.card = 9 := by simp [S, sz]
    have eN j : nbr j v = S.filter fun w => c s(v, w) = j := by ext; simp [nbr, S]
    have tot j : (nbr j v).card + (out j v).card = 9 := by
      have eO : out j v = S.filter fun w => ¬ c s(v, w) = j := by ext; simp [out, S]
      rw [eN, eO, card_filter_add_card_filter_not, s9]
    have lo j : 3 ≤ (nbr j v).card := by
      by_contra! sm; have := tot j; have := (split j v (by omega)).1; omega
    have sm : ∑ j, (nbr j v).card = 9 := by
      simp_rw [eN]; simpa [s9] using sum_card_fiberwise_eq_card_filter S univ fun w => c s(v, w)
    simp [Fin.sum_univ_three] at sm
    have := lo 0; have := lo 1; have := lo 2; have := tot 0; omega
  let Ts := (univ : Finset (Finset V)).filter (tri 0)
  have cov : Ts.biUnion id = univ := eq_univ_iff_forall.mpr fun v => by
    have hv := (deg v).2
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (out 0 v).card)
    obtain ⟨_, A, B, tA, tB, hAB⟩ := split 0 a (deg a).2.ge
    have va : v ∈ out 0 a := by
      simp [out] at ha ⊢; exact ⟨Ne.symm ha.1, Sym2.eq_swap ▸ ha.2⟩
    rw [← hAB, mem_union] at va
    rcases va with hA | hB
    · exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, tA⟩, hA⟩
    · exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, tB⟩, hB⟩
  have pw : (Ts : Set (Finset V)).PairwiseDisjoint id := fun T hT U hU ne =>
    disjoint_left.mpr fun x xT xU => by
      have tT := (mem_filter.mp hT).2; have tU := (mem_filter.mp hU).2
      obtain ⟨y, yU, yT⟩ := not_subset.mp fun hu => ne ((eq_iff_card_le_of_subset hu).mp (by rw [tT.1, tU.1])).symm
      have sm := (card_le_card (show T ∩ U ⊆ T.filter fun z => c s(y, z) = 0 from fun z hz =>
        let ⟨zt, zu⟩ := mem_inter.mp hz; mem_filter.mpr ⟨zt, tU.2 y yU z zu fun e => yT (e ▸ zt)⟩)).trans (oneT tT yT)
      have cap := (card_le_card (show T ∪ U ⊆ insert x (nbr 0 x) from fun z hz => by
        by_cases e : x = z
        · simp [e]
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, Ne.symm e,
            (mem_union.mp hz).elim (tT.2 x xT z · e) (tU.2 x xU z · e)⟩))).trans (card_insert_le x (nbr 0 x))
      have := (deg x).1; have := card_union_add_card_inter T U; omega
  have h10 : 10 = Ts.card * 3 := by
    calc 10 = (univ : Finset V).card := by simp [sz]
      _ = (Ts.biUnion id).card := by rw [cov]
      _ = ∑ T ∈ Ts, T.card := card_biUnion pw
      _ = Ts.card * 3 := sum_const_nat fun T hT => (mem_filter.mp hT).2.1
  omega
