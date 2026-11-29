import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# The budget-eight case of the odd-five reduction of Erdős #1052

The fixed seed has nineteen terminal twos. Removing its compulsory three
leaves at most sixteen ordinary primes, each congruent to one modulo three.
Successively strip the smallest such prime. Its successor consumes powers
of two and five and a subproduct of the available numerator primes.
A telescoping product bounds the next prime in each state. The final finite
certificate is evaluated in the Lean kernel.

The definitions of visits and the two-seed ledger are from @sobrien032's
odd-five reduction (lefttosolve2/open-math-agents PR 70429).
-/

/-! Finite factor forests with one exceptional power of five. -/
namespace ForestBudget

def succProd (xs : List ℕ) := (xs.map Nat.succ).prod

theorem prod_le_succ (xs : List ℕ) : xs.prod ≤ succProd xs := by
  induction xs with
  | nil => simp [succProd]
  | cons x xs ih => exact Nat.mul_le_mul (Nat.le_succ x) ih

theorem telescoping (p : ℕ) (xs : List ℕ) (hp : ∀ x∈xs, p≤x) :
    (p-xs.length)*succProd xs ≤ p*xs.prod := by
  induction xs with
  | nil => simp [succProd]
  | cons x xs ih =>
    have px := hp x (by simp)
    have h := ih (fun y hy => hp y (by simp [hy]))
    simp only [List.length_cons,List.prod_cons]
    change (p-(xs.length+1))*((x+1)*succProd xs) ≤ p*(x*xs.prod)
    by_cases lt : xs.length < p
    · have a : p-xs.length=(p-(xs.length+1))+1 := by omega
      have b : p-(xs.length+1) ≤ x := by omega
      have step : (p-(xs.length+1))*(x+1) ≤ x*(p-xs.length) := by rw [a]; nlinarith
      calc
        _ = ((p-(xs.length+1))*(x+1))*succProd xs := by ring
        _ ≤ (x*(p-xs.length))*succProd xs := Nat.mul_le_mul_right _ step
        _ = x*((p-xs.length)*succProd xs) := by ring
        _ ≤ x*(p*xs.prod) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | a::as =>
    (splits as).map (fun z => (a*z.1,z.2)) ++
      (splits as).map (fun z => (z.1,a::z.2))

theorem split_dvd {d : ℕ} (xs : List ℕ) (hp : ∀ p∈xs, p.Prime) (hd : d∣xs.prod) :
    ∃ rest, (d,rest) ∈ splits xs ∧ xs.prod = d*rest.prod ∧ ∀ p∈rest, p∈xs := by
  induction xs generalizing d with
  | nil =>
    have hd' : d=1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[],by decide,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hd
    obtain ⟨rest,hr,eq,sub⟩ := ih (fun p h => hp p (by simp [h])) hv
    rcases (Nat.dvd_prime (hp x (by simp))).mp hu with rfl | rfl
    · refine ⟨x::rest,?_,?_,?_⟩
      · simp only [one_mul,splits,List.mem_append,List.mem_map]
        exact Or.inr ⟨_,hr,rfl⟩
      · simp [eq]; ring
      · intro p h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (sub p h)
    · refine ⟨rest,?_,?_,fun p h => List.mem_cons_of_mem _ (sub p h)⟩
      · simp only [splits,List.mem_append,List.mem_map]
        exact Or.inl ⟨_,hr,rfl⟩
      · simp [eq,mul_assoc]

structure State where
  last : ℕ
  slots : List ℕ
  w : ℕ
  m : ℕ
  deriving DecidableEq, Repr

def State.num (s : State) := 3*2^(s.w+1)*s.slots.prod
def State.den (s : State) := 5^s.m

structure Fits (s : State) (v : ℕ) (xs : List ℕ) : Prop where
  slotsPrime : ∀ p∈s.slots, p.Prime ∧ p≠2
  atoms : ∀ p∈xs, s.last<p ∧ p≤5^(s.m+v) ∧ p.Prime ∧ p%3=1 ∧ 3<p
  sorted : xs.Pairwise (· < ·)
  eqn : (5^(s.m+v)+1)*succProd xs = (3*2^(s.w+1)*s.slots.prod)*5^v*xs.prod

private theorem coprime_two {p : ℕ} (hp : p.Prime) (ne : p≠2) : Nat.Coprime 2 p :=
  ((hp.coprime_iff_not_dvd).mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm

theorem length_budget {s v xs} (h : Fits s v xs) : xs.length ≤ s.w := by
  have evenprod : 2^xs.length ∣ succProd xs := by
    have go (ys : List ℕ) (ok : ∀p∈ys, p.Prime ∧ 3<p) : 2^ys.length ∣ succProd ys := by
      induction ys with
      | nil => simp [succProd]
      | cons p ps ih =>
        obtain ⟨k,hk⟩ := (ok p (by simp)).1.odd_of_ne_two (by have := (ok p (by simp)).2; omega)
        have tw : 2∣p+1 := by omega
        simpa only [List.length_cons,pow_succ',succProd,List.map_cons,List.prod_cons] using
          Nat.mul_dvd_mul tw (ih (fun q hq => ok q (by simp [hq])))
    exact go xs fun p h' => ⟨(h.atoms p h').2.2.1,(h.atoms p h').2.2.2.2⟩
  have powodd : Odd (5^(s.m+v) : ℕ) := Odd.pow (by decide : Odd (5:ℕ))
  obtain ⟨k,hk⟩ := powodd
  have hd : 2^(xs.length+1) ∣ (5^(s.m+v)+1)*succProd xs := by
    rw [pow_succ']; exact Nat.mul_dvd_mul (by omega) evenprod
  rw [h.eqn] at hd
  let tail := 3*s.slots.prod*5^v*xs.prod
  have cp : Nat.Coprime 2 tail := by
    have hs := Nat.coprime_list_prod_right_iff.mpr (fun p hp => coprime_two (h.slotsPrime p hp).1 (h.slotsPrime p hp).2)
    have hx := Nat.coprime_list_prod_right_iff.mpr (fun p hp => coprime_two (h.atoms p hp).2.2.1 (by have := (h.atoms p hp).2.2.2.2; omega))
    exact (((by decide : Nat.Coprime 2 3).mul_right hs).mul_right ((by decide : Nat.Coprime 2 5).pow_right _)).mul_right hx
  have dd : 2^(xs.length+1) ∣ 2^(s.w+1)*tail := by convert hd using 1 <;> dsimp [tail] <;> ring
  have dv := (cp.pow_left (xs.length+1)).dvd_of_dvd_mul_right dd
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp dv
  omega

def trial (p : ℕ) := ((List.range 99).all fun k => decide (p≤k+2 ∨ p%(k+2)≠0))

theorem trial_prime {p : ℕ} (hp : p.Prime) : trial p = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true
  by_contra! hn
  have d : k+2 ∣ p := Nat.dvd_of_mod_eq_zero hn.2
  rcases (Nat.dvd_prime hp).mp d with eq|eq <;> omega

end ForestBudget

namespace ForestBudget

theorem mass_bounds {s v p ps} (h : Fits s v (p::ps)) :
    s.den*(p+1) < s.num*p ∧ s.num*p ≤ s.den*p+s.num*(s.w+1) := by
  let X := 5^(s.m+v)
  have posX : 0<X := by dsimp [X]; positivity
  have ppos := (h.atoms p (by simp)).2.2.2.2
  have pspos : 0<ps.prod := Nat.pos_of_ne_zero <| List.prod_ne_zero <| by
    intro hh
    have := (h.atoms 0 (by simp [hh])).2.2.2.2
    omega
  have scale : s.den*5^v = X := by simp [State.den,X,pow_add]
  have eq : s.den * ((X+1)*((p+1)*succProd ps)) = s.num*(X*(p*ps.prod)) := by
    have hh := congrArg (fun z : ℕ => s.den*z) h.eqn
    change s.den*((X+1)*((p+1)*succProd ps)) = s.den*(s.num*5^v*(p*ps.prod)) at hh
    rw [hh,← scale]; ring
  have dp : 0<s.den*(p+1) := by unfold State.den; positivity
  have dlow : (s.den*(p+1))*(X*ps.prod) < (s.num*p)*(X*ps.prod) := calc
    _ < (s.den*(p+1))*((X+1)*ps.prod) := by gcongr <;> omega
    _ ≤ (s.den*(p+1))*((X+1)*succProd ps) := by gcongr; exact prod_le_succ ps
    _ = s.den*((X+1)*((p+1)*succProd ps)) := by ring
    _ = _ := eq.trans (by ring)
  have low := (Nat.mul_lt_mul_right (Nat.mul_pos posX pspos)).mp dlow
  refine ⟨low,?_⟩
  let ys := X::p::ps
  have bound : ∀x∈ys, p≤x := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (h.atoms p (by simp)).2.1
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp h.sorted).1 x mem |>.le
  have tel := telescoping p ys bound
  have pv : 0<ys.prod := Nat.mul_pos posX (Nat.mul_pos (by omega) pspos)
  have val : s.den*succProd ys = s.num*ys.prod := eq
  have t : (p-ys.length)*s.num ≤ s.den*p := by
    apply Nat.le_of_mul_le_mul_right _ pv
    calc
      _ = (p-ys.length)*(s.num*ys.prod) := by ring
      _ = s.den*((p-ys.length)*succProd ys) := by rw [← val]; ring
      _ ≤ s.den*(p*ys.prod) := Nat.mul_le_mul_left _ tel
      _ = _ := by ring
  have len : ys.length≤ s.w+1 := Nat.succ_le_succ (length_budget h)
  have dec : p≤(p-ys.length)+(s.w+1) := by omega
  calc
    _ ≤ s.num*((p-ys.length)+(s.w+1)) := Nat.mul_le_mul_left _ dec
    _ ≤ _ := by rw [Nat.mul_add,Nat.mul_comm s.num (p-ys.length)]; omega

theorem terminal_eq {s v} (h : Fits s v []) : s.num = s.den+1 := by
  have eq : s.den*5^v+1 = s.num*5^v := by simpa [State.den,State.num,succProd,pow_add] using h.eqn
  have pv : 0 < (5:ℕ)^v := by positivity
  have gt : s.den < s.num := by
    by_contra! hh
    have := Nat.mul_le_mul_right (5^v) hh
    omega
  have le : s.num ≤ s.den+1 := by
    by_contra! hh
    have bad := Nat.mul_le_mul_right (5^v) (show s.den+2≤ s.num by omega)
    rw [Nat.add_mul] at bad
    omega
  omega

/-- The successor of the least remaining prime consumes powers of two and five
and a subproduct of the available numerators. -/
theorem successor {s v p ps} (h : Fits s v (p::ps)) :
    ∃ i≤ s.w, ∃ g≤v, ∃ d rest, (d,rest)∈splits s.slots ∧
      p+1 = 2^i*5^g*d ∧ Fits ⟨p,p::rest,s.w-i,s.m+g⟩ (v-g) ps := by
  have pp := h.atoms p (by simp)
  have oddX : Odd (5^(s.m+v) : ℕ) := Odd.pow (by decide : Odd (5:ℕ))
  obtain ⟨x,hx⟩ := oddX
  have eq' : (x+1)*((p+1)*succProd ps) = 3*2^s.w*s.slots.prod*5^v*(p::ps).prod := by
    have eq := h.eqn
    change (5^(s.m+v)+1)*((p+1)*succProd ps) = _ at eq
    rw [hx,pow_succ] at eq
    nlinarith only [eq]
  have dvd : p+1 ∣ (2^s.w*5^v*s.slots.prod)*(3*(p::ps).prod) := by
    have dv : p+1 ∣ (x+1)*((p+1)*succProd ps) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [eq'] at dv
    convert dv using 1 <;> ring
  have cp : Nat.Coprime (p+1) (3*(p::ps).prod) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply (Nat.prime_three.coprime_iff_not_dvd).mpr
      intro d
      have := Nat.mod_eq_zero_of_dvd d
      omega
    · apply Nat.coprime_list_prod_right_iff.mpr
      intro r hr
      have rr := (h.atoms r hr).2.2.1
      apply Nat.Coprime.symm
      apply rr.coprime_iff_not_dvd.mpr
      intro d
      have rp : p≤r := by
        rcases List.mem_cons.mp hr with rfl|hr
        · omega
        · exact ((List.pairwise_cons.mp h.sorted).1 r hr).le
      have le := Nat.le_of_dvd (by omega : 0<p+1) d
      by_cases same : p=r
      · subst r
        have step := Nat.dvd_sub d (dvd_refl p)
        simp at step
        omega
      · have same' : r=p+1 := by omega
        obtain ⟨b,hb⟩ := pp.2.2.1.odd_of_ne_two (by have := pp.2.2.2.2; omega)
        have tw : 2∣r := by omega
        rcases (Nat.dvd_prime rr).mp tw with eq|eq <;> omega
  obtain ⟨u,d,hu,hd,pd⟩ := dvd_mul.mp (cp.dvd_of_dvd_mul_right dvd)
  obtain ⟨b,f,hb,hf,bf⟩ := dvd_mul.mp hu
  obtain ⟨i,hi,bi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  obtain ⟨g,hg,fg⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hf
  obtain ⟨rest,hrest,rep,sub⟩ := split_dvd s.slots (fun y hy => (h.slotsPrime y hy).1) hd
  have shape : p+1=2^i*5^g*d := by rw [pd,bf,bi,fg]
  refine ⟨i,hi,g,hg,d,rest,hrest,shape,?_⟩
  have vm : s.m+g+(v-g)=s.m+v := by omega
  have vv : 5^v=5^g*5^(v-g) := by rw [← pow_add]; congr 1; omega
  have ww : 2^(s.w+1)=2^i*2^(s.w-i+1) := by rw [← pow_add]; congr 1; omega
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨pp.2.2.1,by have := pp.2.2.2.2; omega⟩
    · exact h.slotsPrime r (sub r hr)
  · intro r hr
    have hh := h.atoms r (List.mem_cons_of_mem _ hr)
    exact ⟨(List.pairwise_cons.mp h.sorted).1 r hr,by simpa [vm] using hh.2.1,hh.2.2⟩
  · exact (List.pairwise_cons.mp h.sorted).2
  · change (5^(s.m+g+(v-g))+1)*succProd ps = 3*2^(s.w-i+1)*(p*rest.prod)*5^(v-g)*ps.prod
    rw [vm]
    have eq := h.eqn
    change (5^(s.m+v)+1)*((p+1)*succProd ps) = 3*2^(s.w+1)*s.slots.prod*5^v*(p*ps.prod) at eq
    rw [shape,ww,rep,vv] at eq
    have pos : 0<2^i*5^g*d := by rw [← shape]; omega
    apply Nat.eq_of_mul_eq_mul_left pos
    nlinarith only [eq]

end ForestBudget

namespace ForestBudget

def State.upper (s : State) := s.num*(s.w+1)/(s.num-s.den)

def admissible (s : State) (p : ℕ) : Bool :=
  decide (s.last<p ∧ p≤ s.upper ∧ s.den*(p+1)<s.num*p ∧ p%3=1) && trial p

def children (s : State) : List State :=
  (splits s.slots).flatMap fun z =>
    (List.range (s.w+1)).flatMap fun i =>
      (List.range (Nat.log 5 (s.upper+1)+1)).filterMap fun g =>
        let p := 2^i * 5^g * z.1 - 1
        if admissible s p then some ⟨p,p::z.2,s.w-i,s.m+g⟩ else none

theorem in_children {s v p ps} (h : Fits s v (p::ps)) :
    ∃ t∈children s, ∃ v', Fits t v' ps := by
  obtain ⟨low,cap⟩ := mass_bounds h
  have gt : s.den < s.num := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    nlinarith only [this, low]
  have lim : p≤ s.upper := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<s.num-s.den)).mpr
    have eq : s.num=s.num-s.den+s.den := by omega
    nlinarith only [cap,congrArg (fun x : ℕ => x*p) eq]
  obtain ⟨i,hi,g,hg,d,rest,mem,shape,child⟩ := successor h
  have big : 5^g ≤ p+1 := by
    have nd : 0<d := by
      by_contra! z
      have dz : d=0 := by omega
      simp [dz] at shape
    have hi' : 0<(2:ℕ)^i := by positivity
    rw [shape]
    calc
      _ ≤ 2^i*5^g := Nat.le_mul_of_pos_left _ hi'
      _ ≤ _ := Nat.le_mul_of_pos_right _ nd
  have gl : g ≤ Nat.log 5 (s.upper+1) := Nat.le_log_of_pow_le (by decide : 1<(5:ℕ)) (big.trans (Nat.succ_le_succ lim))
  have ok : admissible s p = true := by
    simp [admissible,(h.atoms p (by simp)).1,lim,low,(h.atoms p (by simp)).2.2.2.1,
      trial_prime (h.atoms p (by simp)).2.2.1]
  refine ⟨_,?_,_,child⟩
  apply List.mem_flatMap.mpr
  refine ⟨(d,rest),mem, List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨g,List.mem_range.mpr (by omega),?_⟩
  simp only [show 2^i*5^g*d-1=p by omega,ok,if_true]

/-- Returns false only if every candidate continuation has been excluded. -/
def survives : ℕ → State → Bool
  | 0,s => decide (s.num=s.den+1)
  | n+1,s => decide (s.num=s.den+1) || (children s).any (survives n)

theorem survives_of_fits {s v xs} (h : Fits s v xs) {n} (bound : xs.length≤n) :
    survives n s = true := by
  induction n generalizing s xs v with
  | zero =>
    have emp : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact decide_eq_true (terminal_eq h)
  | succ n ih =>
    cases xs with
    | nil => simp [survives,terminal_eq h]
    | cons p ps =>
      obtain ⟨t,ht,v',hh⟩ := in_children h
      apply Bool.or_eq_true_iff.mpr
      right
      exact List.any_eq_true.mpr ⟨t,ht,ih hh (by simpa using bound)⟩

def initial : State := ⟨3,[],16,8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem budget_eight_empty {v xs} (h : Fits initial v xs) : False := by
  have b : xs.length≤16 := length_budget h
  have x := survives_of_fits h b
  have empty : survives 16 initial = false := by decide +kernel
  simp [empty] at x

end ForestBudget

noncomputable section

namespace ForestBudget
open Finset

abbrev atom (p r : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec =>
  (if n=r then 1 else 0) + if n.Prime ∧ 2<n ∧ n≠5 then
    ((n+1).primeFactorsList.map (fun q => if h : q<n then rec q h else 0)).sum else 0)
abbrev V (n r : ℕ) := (n.primeFactorsList.map (fun p => atom p r)).sum
abbrev support (a e : ℕ) := (Icc 3 (max (1+2^a) (1+5^e))).filter
  (fun p => p.Prime ∧ p≠5 ∧ 0<V (1+2^a) p+V (1+5^e) p)

theorem recover {Q q v : ℕ} {D : Finset ℕ} (nz : Q≠0)
    (ord : ∀p∈D, p.Prime ∧ p≠2 ∧ p≠5)
    (ledger : ∀r, V Q r = (if r=2 then q else 0)+(if r=5 then v else 0)+(if r∈D then 1 else 0)) :
    Q*(∏p∈D,(p+1))=2^q*5^v*(∏p∈D,p) := by
  classical
  have vm : ∀{x y : ℕ}, x≠0 → y≠0 → ∀r, V (x*y) r=V x r+V y r := @Q5Descent.visits_mul
  have vp : ∀{b : ℕ}, b≠0 → ∀k r, V (b^k) r=k*V b r := @Q5Descent.visits_pow
  have vD : ∀(s : Finset ℕ) (f : ℕ→ℕ), (∀p∈s,f p≠0) → ∀ r,
      V (∏p∈s,f p) r=∑p∈s,V (f p) r := @Q5Descent.visits_prod
  have v2 : ∀r,V 2 r=(if 2=r then 1 else 0) := @Q5Descent.visits_two
  have v5 : ∀r,V 5 r=(if 5=r then 1 else 0) := @Q5Descent.visits_five
  have vo : ∀{p : ℕ}, p.Prime → p≠2 → p≠5 → ∀r,
      V p r=(if p=r then 1 else 0)+V (p+1) r := @Q5Descent.visits_ordinary
  have inj : ∀{x y : ℕ}, x≠0 → y≠0 → (∀r,V x r=V y r) → x=y := @Q5Descent.visits_injective
  have dn : (∏p∈D,p)≠0 := prod_ne_zero_iff.mpr (fun p hp => (ord p hp).1.ne_zero)
  have ds : (∏p∈D,(p+1))≠0 := prod_ne_zero_iff.mpr (fun (p : ℕ) _ => Nat.succ_ne_zero p)
  apply inj (mul_ne_zero nz ds) (mul_ne_zero (by positivity) dn)
  intro r
  rw [vm nz ds,vm (by positivity) dn,vm (by positivity) (by positivity),vp (by decide : (2:ℕ)≠0),
    vp (by decide : (5:ℕ)≠0),v2,v5,vD D (fun p=>p+1) (fun p _=>Nat.succ_ne_zero p),vD D (fun p=>p) (fun p hp=>(ord p hp).1.ne_zero)]
  have sum : (∑p∈D,V p r) = (if r∈D then 1 else 0)+(∑p∈D,V (p+1) r) := by
    calc
      _ = ∑p∈D, ((if p=r then 1 else 0)+V (p+1) r) :=
        sum_congr rfl (fun p hp => vo (ord p hp).1 (ord p hp).2.1 (ord p hp).2.2 r)
      _ = _ := by rw [sum_add_distrib]; simp
  have term (j k : ℕ) : k*(if j=r then 1 else 0) = if r=j then k else 0 := by
    by_cases eq : r=j
    · subst j; simp
    · simp [eq,Ne.symm eq]
  rw [sum,ledger,term,term]
  omega

theorem fit_of_counts {a e : ℕ} (six : 6∣1+5^e)
    (q : V (1+5^e) 2=19) (b : e-V (1+5^e) 5=8)
    (mods : ∀ p∈support a e, p%3≠2)
    (counts : ∀r, V (1+2^a) r+V (1+5^e) r =
      (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈support a e then 1 else 0)) :
    ∃v xs, Fits ⟨3,[],16,8⟩ v xs := by
  classical
  let Q := 1+5^e
  let v := V Q 5
  let D := (support a e).filter (fun p => 0<V Q p)
  have nz : Q≠0 := by dsimp [Q]; positivity
  have ordinary (p : ℕ) (hp : p∈D) : p.Prime ∧ p≠2 ∧ p≠5 := by
    obtain ⟨hs,_⟩ := mem_filter.mp hp
    exact @Q5Descent.support_prime a e p hs
  have three : 3∈D := by
    have dvd : 3∣Q := dvd_trans (by decide : 3∣6) six
    obtain ⟨z,hz⟩ := dvd
    have zn : z≠0 := by intro h; simp [h] at hz; exact nz hz
    have vm : ∀{x y : ℕ}, x≠0 → y≠0 → ∀r, V (x*y) r=V x r+V y r := @Q5Descent.visits_mul
    have vpr : ∀{p : ℕ}, p.Prime → ∀r,V p r=atom p r := @Q5Descent.visits_prime
    have diag : ∀p,atom p p=1 := @Q5Descent.atom_diagonal
    have lo : 0<V Q 3 := by rw [hz,vm (by decide) zn,vpr Nat.prime_three,diag]; omega
    have h := counts 3
    change V (1+2^a) 3 + V Q 3 = _ at h
    simp only [show (3:ℕ)≠2 by decide,show (3:ℕ)≠5 by decide,if_false,zero_add] at h
    have hs : 3∈support a e := by by_contra hn; simp [hn] at h; omega
    exact mem_filter.mpr ⟨hs,lo⟩
  have ledger (r : ℕ) : V Q r = (if r=2 then 19 else 0)+(if r=5 then v else 0)+(if r∈D then 1 else 0) := by
    by_cases t : r=2
    · subst r
      have off : 2∉D := fun hp => (ordinary 2 hp).2.1 rfl
      simpa [off] using q
    by_cases f : r=5
    · subst r
      have off : 5∉D := fun hp => (ordinary 5 hp).2.2 rfl
      simp [off,v]
    have h := counts r
    change V _ r + V Q r = _ at h
    simp only [if_neg t,if_neg f,zero_add] at h ⊢
    by_cases md : r∈D
    · have ms := (mem_filter.mp md).1
      have ps := (mem_filter.mp md).2
      rw [if_pos md]
      rw [if_pos ms] at h
      omega
    · rw [if_neg md]
      by_contra! pos
      have ps : 0<V Q r := by omega
      have ms : r∈support a e := by by_contra hn; rw [if_neg hn] at h; omega
      exact md (mem_filter.mpr ⟨ms,ps⟩)
  have bal := recover nz ordinary ledger
  let T := D.erase 3
  let xs := T.sort
  have vE : 8+v=e := by change e-v=8 at b; omega
  have ds := prod_erase_mul (s:=D) (fun n : ℕ => n+1) three
  have dn := prod_erase_mul (s:=D) (fun n : ℕ => n) three
  have xs1 : succProd xs = ∏p∈T,(p+1) := ((T.sort_perm_toList (· ≤ ·)).map Nat.succ).prod_eq.trans (T.prod_map_toList Nat.succ)
  have xs0 : xs.prod = ∏p∈T,p := (T.sort_perm_toList (· ≤ ·)).prod_eq.trans T.prod_toList
  refine ⟨v,xs,?_⟩
  constructor
  · simp
  · intro p hp
    have ht : p∈T := (mem_sort _).mp hp
    obtain ⟨ne,hd⟩ := mem_erase.mp ht
    have prop := ordinary p hd
    have hs := (mem_filter.mp hd).1
    have po := (mem_filter.mp hd).2
    have lo := (mem_Icc.mp (mem_filter.mp hs).1).1
    have vtop : ∀ {n r : ℕ}, n≠0 → n<r → V n r=0 := @Q5Descent.visits_above
    have cap : p≤Q := by by_contra! bad; have := vtop nz bad; omega
    have diff : p≠Q := by
      intro eq
      have dd : 6∣p := eq ▸ six
      rcases (Nat.dvd_prime prop.1).mp dd with h|h
      · omega
      · exact (by decide : ¬Nat.Prime 6) (h ▸ prop.1)
    have div3 : ¬3∣p := by
      intro d
      exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prop.1).mp d).symm
    have mod := mods p hs
    have mod0 : p%3≠0 := fun z => div3 (Nat.dvd_of_mod_eq_zero z)
    change 3<p ∧ p≤5^(8+v) ∧ p.Prime ∧ p%3=1 ∧ 3<p
    dsimp [Q] at cap diff
    rw [vE]
    exact ⟨by omega,by omega,prop.1,by omega,by omega⟩
  · exact T.sortedLT_sort.pairwise
  · change (5^(8+v)+1)*succProd xs = (3*2^(16+1)*[].prod)*5^v*xs.prod
    rw [vE,xs1,xs0]
    change Q*(∏p∈D,(p+1))=2^19*5^v*(∏p∈D,p) at bal
    rw [← ds,← dn] at bal
    change (1+5^e)*((∏p∈T,(p+1))*(3+1))=2^19*5^v*((∏p∈T,p)*3) at bal
    norm_num at bal ⊢
    nlinarith only [bal]

end ForestBudget
end

namespace ForestBudget
open Finset

/-- The entire budget-eight component of the odd-five reduction is empty. -/
theorem eight :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
  dsimp only
  intro e he hq hb
  change e-V (1+5^e) 5=8 at hb
  have phase : V (1+5^e) 2 = Nat.log 2 (5^(e-V (1+5^e) 5))+1 := hq.2.2
  rw [hb] at phase
  have q : V (1+5^e) 2=19 := phase.trans (by decide)
  refine ⟨0,?_⟩
  intro a model allocations p pp pd
  have cert := model.2.1
  have counts : ∀r, V (1+2^a) r+V (1+5^e) r =
      (if r=2 then a+1 else 0)+(if r=5 then e else 0)+(if r∈support a e then 1 else 0) :=
    @Q5Descent.certificate_counts a e cert
  obtain ⟨v,xs,h⟩ := fit_of_counts he.2.2.1 q hb cert.2.2.2.2.2.2.1 counts
  exact (budget_eight_empty h).elim

end ForestBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := ForestBudget.eight
