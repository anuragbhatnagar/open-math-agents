import FixedCoreShell

/-! A varying-core compactness obstruction for Erdős 1052.
We adapt @manolosake's compactness argument and stabilization lemmas from
Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H1 (commit 4a86a76733),
following @tctx's fixed-core limit proposal. The shell estimates are from
FixedCoreShell, and the R2 product formula comes from @ubuwaits and
@adammcarter. Repeated odd prime powers may escape to infinity. The two
main results are varying_core_limit and many_small_ordinary_primes. -/
namespace Erdos1052Variable
open Finset Filter Topology Erdos1052Shell
open scoped ArithmeticFunction.Omega

def bases (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
def component (n p : ℕ) := p ^ n.factorization p
def repeated (n : ℕ) := (bases n).image (component n)
noncomputable def wt (q : ℕ) : ℝ := Real.log (1 + 1/(q:ℝ))
noncomputable def mass (D : Finset ℕ) := ∑ q ∈ D, wt q

private theorem wt_nonneg (q : ℕ) : 0 ≤ wt q := by
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private theorem wt_le (q : ℕ) : wt q ≤ 1/(q:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (x := 1 + 1/(q:ℝ)) (by positivity)
  unfold wt
  linarith

theorem repeated_card (n : ℕ) : (repeated n).card ≤ Ω (oddCore n) := by
  have h : (oddCore n).primeFactors = bases n :=
    OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart (filter_subset _ _)
  calc
    _ ≤ (bases n).card := card_image_le
    _ = (oddCore n).primeFactors.card := by rw [h]
    _ ≤ _ := List.toFinset_card_le _

private theorem comp_inj {n : ℕ} : Set.InjOn (component n) (n.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have ex {r : ℕ} (hr : r ∈ n.primeFactors) : n.factorization r ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hr)
  have a := Nat.primeFactors_prime_pow (ex hp) pp
  have b := Nat.primeFactors_prime_pow (ex hq) pq
  change p ^ n.factorization p = q ^ n.factorization q at eq
  rw [eq, b] at a
  exact (singleton_inj.mp a).symm

/-- Full odd Euler mass, in logarithmic coordinates. -/
theorem exact_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    mass (ordinary n) + mass (repeated n) =
      Real.log 2 - wt (2 ^ n.factorization 2) := by
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < component n p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have prodEq : (∏ p ∈ n.primeFactors, (1 + 1 / (component n p : ℝ))) = 2 := by
    have eq := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have hnum : (∏ p ∈ n.primeFactors, (1 + (component n p : ℝ))) = 2 * (n : ℝ) := by
      exact_mod_cast eq
    have hden : (∏ p ∈ n.primeFactors, (component n p : ℝ)) = (n : ℝ) := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1 + (component n p : ℝ)) / (component n p : ℝ) := by
        apply prod_congr rfl; intro p hp
        have nz : (component n p : ℝ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
        field_simp
        ring
      _ = _ := by rw [prod_div_distrib, hnum, hden]; field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.2.ne']
  have total := congrArg Real.log prodEq
  rw [Real.log_prod (fun p _ => by positivity)] at total
  change ∑ p ∈ n.primeFactors, wt (component n p) = _ at total
  have partition : ordinary n ∪ bases n = n.primeFactors.erase 2 := by
    ext x; simp [ordinary, bases]; tauto
  have disj : Disjoint (ordinary n) (bases n) := disjoint_left.mpr
    (fun _ hp hq => (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2)
  rw [← add_sum_erase _ _ two, ← partition, sum_union disj] at total
  have same : (∑ p ∈ ordinary n, wt (component n p)) = mass (ordinary n) := by
    apply sum_congr rfl; intro p hp; simp [component, (mem_filter.mp hp).2.2]
  have rep : mass (repeated n) = ∑ p ∈ bases n, wt (component n p) :=
    sum_image (fun _ hx _ hy he => comp_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he)
  rw [same] at total
  rw [rep]
  change wt (2 ^ n.factorization 2) + _ = _ at total
  linarith

def Stable (D : ℕ → Finset ℕ) (L : Set ℕ) := ∀ q, ∀ᶠ i in atTop, q ∈ D i ↔ q ∈ L

private theorem stabilize (D : ℕ → Finset ℕ) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ Stable (D ∘ φ) L := by
  let x (i q : ℕ) : Bool := decide (q ∈ D i)
  obtain ⟨l,φ,mono,h⟩ := CompactSpace.tendsto_subseq x
  refine ⟨{q | l q = true}, φ, mono, ?_⟩
  intro q
  have hq := tendsto_pi_nhds.mp h q
  rw [nhds_discrete Bool, tendsto_pure] at hq
  filter_upwards [hq] with i hi
  change decide (q ∈ D (φ i)) = l q at hi
  change q ∈ D (φ i) ↔ l q = true
  simp [← hi]

private theorem stable_subset {D : ℕ → Finset ℕ} {L : Set ℕ} (h : Stable D L)
    (F : Finset ℕ) (sub : (F : Set ℕ) ⊆ L) : ∀ᶠ i in atTop, F ⊆ D i := by
  filter_upwards [(eventually_all_finset F).mpr (fun q _ => h q)] with i hi q hq
  exact (hi q hq).mpr (sub hq)

private theorem stable_small {D : ℕ → Finset ℕ} {L : Set ℕ} (h : Stable D L)
    {H : ℕ} (card : ∀ i, (D i).card ≤ H) : L.Finite := by
  by_contra hinf
  obtain ⟨F, sub, size⟩ := Set.Infinite.exists_subset_card_eq hinf (H+1)
  obtain ⟨i, hi⟩ := (stable_subset h F sub).exists
  have := (card_le_card hi).trans (card i)
  omega

noncomputable def lowPart (L : Set ℕ) (t : ℕ) : Finset ℕ := by
  classical exact (Iic (2^t)).filter (· ∈ L)

private theorem stable_prefix {D : ℕ → Finset ℕ} {L : Set ℕ} (h : Stable D L)
    (t : ℕ) : ∀ᶠ i in atTop, (D i).filter (· ∈ Iic (2^t)) = lowPart L t := by
  classical
  filter_upwards [(eventually_all_finset (Iic (2^t))).mpr (fun q _ => h q)] with i hi
  ext p
  by_cases hp : p ∈ Iic (2^t)
  · simp only [lowPart, mem_filter, hp, hi p hp, and_true, true_and]
  · simp only [lowPart, mem_filter, hp, and_false, false_and]



private def low (D : Finset ℕ) (t : ℕ) := D.filter (· ∈ Iic (2^t))
private def high (D : Finset ℕ) (t : ℕ) := D.filter (fun q => 2^t < q)

private theorem mass_split (D : Finset ℕ) (t : ℕ) :
    mass (low D t) + mass (high D t) = mass D := by
  simpa [mass, low, high, not_le] using D.sum_filter_add_sum_filter_not (fun q => q ≤ 2^t) wt

private theorem mass_mono {A B : Finset ℕ} (sub : A ⊆ B) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => wt_nonneg q)

private theorem high_repeated {n H : ℕ} (h : Ω (oddCore n) ≤ H) (t : ℕ) :
    mass (high (repeated n) t) ≤ (H:ℝ)/2^t := by
  calc
    _ ≤ ∑ _q ∈ high (repeated n) t, (1:ℝ)/2^t := sum_le_sum (by
      intro q hq
      apply (wt_le q).trans
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_filter.mp hq).2.le))
    _ = ((high (repeated n) t).card : ℝ)/2^t := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr; exact_mod_cast (show (high (repeated n) t).card ≤ H from
      (card_filter_le ..).trans ((repeated_card n).trans h))

private noncomputable def err (H t : ℕ) : ℝ := (3*(H:ℝ) + 2*((mersenneExponents (t+1)).card : ℝ) + 2)/2^t

private theorem err_zero (H : ℕ) : Tendsto (err H) atTop (𝓝 0) := by
  have hc : Tendsto (fun t : ℕ => (3*(H:ℝ)+6)/2^t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht : Tendsto (fun t : ℕ => (t:ℝ)/2^t) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have major : Tendsto (fun t : ℕ => (3*(H:ℝ)+2*t+6)/2^t) atTop (𝓝 0) := by
    convert hc.add (ht.const_mul 2) using 1
    · ext t; ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds major
  · intro t; dsimp [err]; positivity
  · intro t
    have hM : (mersenneExponents (t+1)).card ≤ t+2 := by
      apply (card_filter_le ..).trans
      simpa [Nat.primesLE_eq_filter_range] using
        (card_filter_le (s:=range (t+1+1)) (p:=Nat.Prime))
    have hm : ((mersenneExponents (t+1)).card : ℝ) ≤ (t:ℝ)+2 := by exact_mod_cast hM
    dsimp [err]
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    linarith

private theorem tails {n H : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : Ω (oddCore n) ≤ H) (t : ℕ) :
    mass (high (ordinary n) t) + mass (high (repeated n) t) ≤ err H t := by
  have hO := log_euler_tail hn t
  rw [Real.log_prod (fun _ _ => by positivity)] at hO
  have eq : high (ordinary n) t = (ordinary n).filter (fun p => 2^t ≤ p-1) := by
    ext p
    have := Nat.two_pow_pos t
    simp only [high, mem_filter, and_congr_right_iff]; intro _; omega
  rw [eq]
  have hr := high_repeated h t
  change (∑ _p ∈ _, _) + _ ≤ _
  apply (add_le_add hO hr).trans
  dsimp [err]
  push_cast
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
  have hh : (Ω (oddCore n) : ℝ) ≤ H := by exact_mod_cast h
  linarith

private theorem mass_limit {n : ℕ → ℕ} (hn : ∀ i, Erdos1052.IsUnitaryPerfect (n i))
    (ha : Tendsto (fun i => (n i).factorization 2) atTop atTop) :
    Tendsto (fun i => mass (ordinary (n i)) + mass (repeated (n i))) atTop (𝓝 (Real.log 2)) := by
  have powlim : Tendsto (fun i => (2:ℝ)^((n i).factorization 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp ha
  have invlim : Tendsto (fun i => (1:ℝ)/(2:ℝ)^((n i).factorization 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop powlim
  have loglim := (Real.continuousAt_log (x:=1+0) (by norm_num)).tendsto.comp
    (tendsto_const_nhds (x:=(1:ℝ)) |>.add invlim)
  have h : Tendsto (fun i => Real.log 2 - Real.log (1+1/(2:ℝ)^((n i).factorization 2)))
      atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x:=Real.log 2)).sub loglim
  apply h.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
  simpa [wt] using (exact_mass (hn i) hi).symm


private theorem stable_bounds {n : ℕ → ℕ} {L U : Set ℕ} {H : ℕ}
    (hn : ∀ i, Erdos1052.IsUnitaryPerfect (n i)) (budget : ∀ i, Ω (oddCore (n i)) ≤ H)
    (ha : Tendsto (fun i => (n i).factorization 2) atTop atTop)
    (hP : Stable (fun i => ordinary (n i)) L) (hR : Stable (fun i => repeated (n i)) U)
    (t : ℕ) :
    mass (lowPart L t) + mass (lowPart U t) ≤ Real.log 2 ∧
    Real.log 2 ≤ mass (lowPart L t) + mass (lowPart U t) + err H t := by
  have cv := mass_limit hn ha
  have fixedP := stable_prefix hP t
  have fixedR := stable_prefix hR t
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds cv
    filter_upwards [fixedP, fixedR] with i pi ri
    rw [← pi, ← ri]
    exact add_le_add (mass_mono (filter_subset ..)) (mass_mono (filter_subset ..))
  · apply le_of_tendsto_of_tendsto cv tendsto_const_nhds
    filter_upwards [fixedP, fixedR] with i pi ri
    change low (ordinary (n i)) t = _ at pi
    change low (repeated (n i)) t = _ at ri
    have p := mass_split (ordinary (n i)) t
    have r := mass_split (repeated (n i)) t
    have b := tails (hn i) (budget i) t
    rw [pi] at p
    rw [ri] at r
    change _ ≤ mass (lowPart L t) + mass (lowPart U t) + err H t
    linarith

private theorem finite_low {U : Set ℕ} (hf : U.Finite) :
    ∀ᶠ t : ℕ in atTop, lowPart U t = hf.toFinset := by
  classical
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (hf.toFinset.sup id))] with t big
  ext p
  simp only [lowPart, mem_filter, mem_Iic, Set.Finite.mem_toFinset]
  exact ⟨And.right, fun hp => ⟨(le_sup (f:=id) (hf.mem_toFinset.mpr hp)).trans big, hp⟩⟩

def euler (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 + 1/(p:ℚ))

private theorem exp_mass (S : Finset ℕ) : Real.exp (mass S) = (euler S : ℝ) := by
  unfold mass euler
  rw [Real.exp_sum]
  push_cast
  apply prod_congr rfl
  intro p _
  exact Real.exp_log (by positivity)

/-- Allow the odd core to change along the sequence. Bounded prime multiplicity
leaves only finitely many persistent repeated powers, but infinitely many
persistent ordinary primes. Their limiting Euler product has an exact rational
value. The last inequality gives a truncation error on every dyadic interval. -/
theorem varying_core_limit (n : ℕ → ℕ) (H : ℕ)
    (hn : ∀ i, Erdos1052.IsUnitaryPerfect (n i))
    (budget : ∀ i, Ω (oddCore (n i)) ≤ H)
    (ha : Tendsto (fun i => (n i).factorization 2) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (L : Set ℕ) (F : Finset ℕ), StrictMono φ ∧ L.Infinite ∧
      (∀ p ∈ L, p.Prime ∧ p ≠ 2) ∧ F.card ≤ H ∧
      Stable (fun i => ordinary (n (φ i))) L ∧ Stable (fun i => repeated (n (φ i))) (F : Set ℕ) ∧
      Tendsto (fun t => (euler (lowPart L t) : ℝ)) atTop (𝓝 ((2/euler F : ℚ) : ℝ)) ∧
      ∀ t, let m := mass (lowPart L t) + mass (lowPart (F : Set ℕ) t)
           m ≤ Real.log 2 ∧ Real.log 2 - m ≤ (3*(H:ℝ) + 2*((mersenneExponents (t+1)).card : ℝ) + 2)/2^t := by
  classical
  obtain ⟨U,f,hf,r⟩ := stabilize (fun i => repeated (n i))
  obtain ⟨L,g,hg,p⟩ := stabilize (fun i => ordinary (n (f i)))
  let φ := f ∘ g
  let v := n ∘ φ
  have mono : StrictMono φ := hf.comp hg
  have hR : Stable (fun i => repeated (v i)) U := fun q => hg.tendsto_atTop.eventually (r q)
  have hP : Stable (fun i => ordinary (v i)) L := p
  have good (i : ℕ) : Erdos1052.IsUnitaryPerfect (v i) := hn (φ i)
  have cost (i : ℕ) : Ω (oddCore (v i)) ≤ H := budget (φ i)
  have inc : Tendsto (fun i => (v i).factorization 2) atTop atTop := ha.comp mono.tendsto_atTop
  have cap (i : ℕ) : (repeated (v i)).card ≤ H := (repeated_card _).trans (cost i)
  have finU := stable_small hR cap
  let F := finU.toFinset
  have coeF : (F : Set ℕ) = U := finU.coe_toFinset
  have fsub : ∀ᶠ i in atTop, F ⊆ repeated (v i) := stable_subset hR F (by rw [coeF])
  have bounds := stable_bounds (n:=v) good cost inc hP hR
  have cv : Tendsto (fun t => mass (lowPart L t) + mass (lowPart U t)) atTop (𝓝 (Real.log 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
      (fun t => sub_le_iff_le_add.mpr (bounds t).2) (fun t => (bounds t).1)
    simpa using (tendsto_const_nhds (x:=Real.log 2)).sub (err_zero H)
  have cvL : Tendsto (fun t => mass (lowPart L t)) atTop (𝓝 (Real.log 2 - mass F)) := by
    apply (cv.sub (tendsto_const_nhds (x:=mass F))).congr'
    filter_upwards [finite_low finU] with t ht
    rw [ht]
    exact add_sub_cancel_right ..
  have infinite : L.Infinite := by
    intro finL
    have eq := tendsto_nhds_unique cvL ((tendsto_const_nhds (x:=mass finL.toFinset)).congr'
      ((finite_low finL).mono fun t ht => congrArg mass ht.symm))
    obtain ⟨i, h1, h2, ht⟩ := (fsub.and ((stable_subset hP finL.toFinset
      (by simp)).and (inc.eventually (eventually_gt_atTop 0)))).exists
    have ep := exact_mass (good i) ht
    have a := mass_mono h1
    have b := mass_mono h2
    have pos : 0 < wt (2 ^ (v i).factorization 2) := by
      apply Real.log_pos
      exact lt_add_of_pos_right _ (by positivity)
    linarith
  have prime (q : ℕ) (hq : q ∈ L) : q.Prime ∧ q ≠ 2 := by
    obtain ⟨i,hi⟩ := (hP q).exists
    obtain ⟨hm,ne,_⟩ := mem_filter.mp (hi.mpr hq)
    exact ⟨Nat.prime_of_mem_primeFactors hm, ne⟩
  obtain ⟨j,hj⟩ := fsub.exists
  refine ⟨φ,L,F,mono,infinite,prime,(card_le_card hj).trans (cap j),hP,coeF.symm ▸ hR,?_,?_⟩
  · have lim := Real.continuous_exp.continuousAt.tendsto.comp cvL
    simpa only [Function.comp_def, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2),
      exp_mass, Rat.cast_div, Rat.cast_ofNat] using lim
  · intro t
    rw [coeF]
    exact ⟨(bounds t).1, sub_le_iff_le_add'.mpr (bounds t).2⟩



/-- A uniform finite-window consequence. The cutoff can depend on the
multiplicity budget and the requested count, but is independent of the
actual odd core, its prime bases, and the unitary perfect number. -/
theorem many_small_ordinary_primes (H k : ℕ) :
    ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Ω (oddCore n) ≤ H →
      T ≤ n.factorization 2 → k ≤ ((ordinary n).filter (· ≤ T)).card := by
  classical
  by_contra! fail
  choose n hn hb hlarge hsmall using fail
  have inc : Tendsto (fun i => (n i).factorization 2) atTop atTop :=
    tendsto_atTop_mono hlarge tendsto_id
  obtain ⟨φ,L,_,hφ,inf,_,_,stable,_⟩ := varying_core_limit n H hn hb inc
  obtain ⟨D, sub, size⟩ := inf.exists_subset_card_eq k
  obtain ⟨i, inside, large⟩ := ((stable_subset stable D sub).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop (D.sup id)))).exists
  have inclusion : D ⊆ (ordinary (n (φ i))).filter (· ≤ φ i) := fun p hp =>
    mem_filter.mpr ⟨inside hp, (le_sup (f:=id) hp).trans large⟩
  exact (not_lt_of_ge (size ▸ card_le_card inclusion)) (hsmall (φ i))

end Erdos1052Variable

#print axioms Erdos1052Variable.varying_core_limit
#print axioms Erdos1052Variable.many_small_ordinary_primes
