import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1

-- Credit: @anuragbhatnagar

/-! The parent split is due to @joe-salamy. The upstream six-prime restriction is due to @thepigeonslastflight. The proof
eliminates every surviving exponent progression at levels 32 and 96. -/

namespace FermatThirtyTwoProof

namespace HaslerLevel

open OMA.R_oeis_a000215_R2

/-- At any lower exponent level, the part of a passing divisor contributed by
the geometric sum is 1 modulo the next power of r. -/
theorem divisor_at_level {t r k j m : ℕ} (hr : r.Prime) (jk : j≤k) (nr : ¬r∣m)
    (pass : m∣2^(t*r^k)-1) :
    ∃ d : ℕ, d∣2^(t*r^j)-1 ∧ d∣m ∧ m ≡ d [MOD r^(j+1)] := by
  let A := 2^(t*r^j)
  let G := ∑ i ∈ Finset.range (r^(k-j)), A^i
  have exp : t*r^k=(t*r^j)*r^(k-j) := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le jk]
  have fac : G*(A-1)=2^(t*r^k)-1 := by
    rw [exp,pow_mul]; exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w,d,wG,dA,wd⟩ := exists_dvd_and_dvd_of_dvd_mul (fac.symm ▸ pass : m∣G*(A-1))
  have wm : w∣m := ⟨d,wd⟩
  have primeStep (q : ℕ) (hq : q.Prime) (qw : q∣w) : q ≡ 1 [MOD r^(j+1)] := by
    let _ : Fact q.Prime := ⟨hq⟩
    have qG := qw.trans wG
    have qr : q≠r := by rintro rfl; exact nr (qw.trans wm)
    have noA : ¬(2:ZMod q)^(t*r^j)=1 := by
      intro one
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr qG
      dsimp [G,A] at z
      push_cast at z
      rw [one] at z
      have div : q∣r^(k-j) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using z)
      exact qr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow div))
    let a := orderOf (2:ZMod q)
    have one := (mersenne_dvd_iff _ _).mp ((qw.trans wm).trans pass)
    have cut : a∣t*r^k := orderOf_dvd_of_pow_eq_one one
    obtain ⟨l,b,lt,br,ab⟩ := Nat.dvd_mul.mp cut
    obtain ⟨i,ik,rfl⟩ := (Nat.dvd_prime_pow hr).mp br
    have ji : j < i := by
      by_contra! bad
      have dv : a∣t*r^j := ab ▸ Nat.mul_dvd_mul lt (pow_dvd_pow r bad)
      exact noA (orderOf_dvd_iff_pow_eq_one.mp dv)
    have nz : (2:ZMod q)≠0 := by
      rintro h
      by_cases zp : t*r^k=0
      · have tz : t=0 := (Nat.mul_eq_zero.mp zp).resolve_right (pow_ne_zero _ hr.ne_zero)
        simp [tz] at noA
      · simp [h,zp] at one
    have ai : r^i∣a := ab ▸ dvd_mul_left _ _
    have bound : r^(j+1)∣q-1 := (pow_dvd_pow r ji).trans (ai.trans (ZMod.orderOf_dvd_card_sub_one nz))
    exact ((Nat.modEq_iff_dvd' hq.one_le).mpr bound).symm
  have lift (z : ℕ) : z∣w → z ≡ 1 [MOD r^(j+1)] := by
    induction z using Nat.recOnMul with
    | zero => intro h; exact (nr ((Nat.dvd_zero _).trans ((h.trans wm)))).elim
    | one => intro _; rfl
    | prime q hq => exact primeStep q hq
    | mul u v hu hv =>
      intro dv
      simpa using (hu ((dvd_mul_right _ _).trans dv)).mul (hv ((dvd_mul_left _ _).trans dv))
  refine ⟨d,dA,⟨w,by rw [wd,mul_comm]⟩,?_⟩
  simpa only [wd,one_mul] using (lift w dvd_rfl).mul_right d

end HaslerLevel

namespace HaslerAurifeuillean

open OMA.R_oeis_a000215_R2

/-- The entire gcd, including every multiplicity at the lower level, represents
the divisor modulo the next prime power. -/
theorem exact_level {t r k j m : ℕ} (hr : r.Prime) (jk : j≤k) (nr : ¬r∣m)
    (pass : m∣2^(t*r^k)-1) :
    m ≡ m.gcd (2^(t*r^j)-1) [MOD r^(j+1)] := by
  let A := 2^(t*r^j)
  let G := ∑ i ∈ Finset.range (r^(k-j)), A^i
  have exp : t*r^k=(t*r^j)*r^(k-j) := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le jk]
  have fac : G*(A-1)=2^(t*r^k)-1 := by
    rw [exp,pow_mul]; exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w,d,wG,dA,wd⟩ := exists_dvd_and_dvd_of_dvd_mul (fac.symm ▸ pass : m∣G*(A-1))
  have wm : w∣m := ⟨d,wd⟩
  have high {q : ℕ} (hq : q.Prime) (qw : q∣w) : ¬(2:ZMod q)^(t*r^j)=1 := by
    let _ : Fact q.Prime := ⟨hq⟩
    have qG := qw.trans wG
    have qr : q≠r := by rintro rfl; exact nr (qw.trans wm)
    intro one
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr qG
    dsimp [G,A] at z
    push_cast at z
    rw [one] at z
    have div : q∣r^(k-j) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using z)
    exact qr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow div))
  have cop : w.Coprime (A-1) := Nat.coprime_of_dvd' (fun q hq qw qa =>
    False.elim (high hq qw ((mersenne_dvd_iff _ _).mp qa)))
  obtain ⟨e,ed,ew,cong⟩ := HaslerLevel.divisor_at_level hr jk (fun h => nr (h.trans wm)) (wm.trans pass)
  have eone : e=1 := Nat.eq_one_of_dvd_coprimes cop ew ed
  have gd : m.gcd (A-1)=d := wd ▸ Nat.gcd_mul_of_coprime_of_dvd cop dA
  change m ≡ m.gcd (A-1) [MOD r^(j+1)]
  rw [gd,wd]
  rw [eone] at cong
  simpa using cong.mul_right d



end HaslerAurifeuillean

namespace HaslerOrderCertificates

/-- A structural recursion on the bit count permits kernel evaluation. -/
private def binaryPowAux {M : Type*} [Monoid M] (a : M) : ℕ → ℕ → M
  | 0, _ => 1
  | fuel+1, e =>
    if e=0 then 1 else
      let r := binaryPowAux a fuel (e/2)
      r*r*(if e%2=0 then 1 else a)

private theorem binaryPowAux_eq {M : Type*} [Monoid M] (a : M) (fuel e : ℕ)
    (bound : e < 2^fuel) : binaryPowAux a fuel e=a^e := by
  induction fuel generalizing e with
  | zero =>
    have z : e=0 := by simpa using bound
    simp [binaryPowAux,z]
  | succ f ih =>
    rw [pow_succ] at bound
    rw [binaryPowAux]
    split_ifs with z even
    · simp [z]
    · change binaryPowAux a f (e/2)*binaryPowAux a f (e/2)*1=a^e
      rw [ih _ (by omega),mul_one,←pow_add,show e/2+e/2=e by omega]
    · change binaryPowAux a f (e/2)*binaryPowAux a f (e/2)*a=a^e
      rw [ih _ (by omega),←pow_add,←pow_succ,show e/2+e/2+1=e by omega]

private def binaryPow {M : Type*} [Monoid M] (a : M) (e : ℕ) : M :=
  binaryPowAux a (e.log2+1) e

theorem binaryPow_eq {M : Type*} [Monoid M] (a : M) (e : ℕ) :
    binaryPow a e=a^e := binaryPowAux_eq _ _ _ (Nat.lt_log2_self)


end HaslerOrderCertificates

namespace HaslerPrimePowerGcdSieve

private def value (minus : Bool) (n x : ℕ) : ℕ :=
  if minus then x^n-1 else x^n+1

private def target (minus : Bool) (q : ℕ) : ZMod q := if minus then 1 else -1

theorem root_iff {q n x : ℕ} (hx : 0<x) (b : Bool) :
    q ∣ value b n x ↔ (x : ZMod q)^n=target b q := by
  cases b <;> simp only [value,target,Bool.false_eq_true,if_false,if_true]
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
        ←eq_neg_iff_add_eq_zero]
  · have h : 1≤x^n := Nat.pow_pos hx
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub h,Nat.cast_pow,Nat.cast_one,sub_eq_zero]

theorem progression {M : Type*} [CommMonoid M] (c p : M) {k h a n e : ℕ}
    (res : k%h=a) (step : p^(h*n*e)=1) :
    ((c*p^k)^n)^e=((c*p^a)^n)^e := by
  have cut : k=a+h*(k/h) := by rw [←res,Nat.mod_add_div]
  calc
    ((c*p^k)^n)^e = c^(n*e)*p^(k*(n*e)) := by rw [←pow_mul,mul_pow,←pow_mul]
    _ = c^(n*e)*p^(a*(n*e)+(h*n*e)*(k/h)) := by
      congr 2
      calc k*(n*e)=(a+h*(k/h))*(n*e) := congrArg (·*(n*e)) cut
           _ = _ := by ring
    _ = ((c*p^a)^n)^e := by rw [pow_add,pow_mul p (h*n*e) (k/h),step,one_pow,mul_one,←pow_mul,mul_pow,←pow_mul]

theorem impossible {q c p k h a n e : ℕ} (b : Bool) (hx : 0<c*p^k) (res : k%h=a)
    (step : (p:ZMod q)^(h*n*e)=1)
    (bad : (((c:ZMod q)*p^a)^n)^e ≠ (target b q)^e) :
    ¬q ∣ value b n (c*p^k) := by
  intro hit
  have root := (root_iff hx b).mp hit
  push_cast at root
  exact bad ((progression (c:ZMod q) p res step).symm.trans (congrArg (·^e) root))

theorem forced {q c p k h a n : ℕ} (b : Bool) (hx : 0<c*p^k) (res : k%h=a)
    (step : (p:ZMod q)^(h*n)=1) (ok : ((c:ZMod q)*p^a)^n=target b q) :
    q ∣ value b n (c*p^k) := by
  apply (root_iff hx b).mpr
  push_cast
  have v:=progression (c:ZMod q) p (n:=n) (e:=1) res (by simpa using step)
  simpa using v.trans (by simpa using ok : (((c:ZMod q)*p^a)^n)^1=(target b q)^1)

theorem no_base {p c k n : ℕ} (hp : p.Prime) (hc : 0<c) (hk : 0<k) (hn : 0<n)
    (b : Bool) : ¬ p ∣ value b n (c*p^k) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hit
  have z := (root_iff (Nat.mul_pos hc (pow_pos hp.pos _)) b).mp hit
  push_cast at z
  cases b <;> simp [target,zero_pow hk.ne',zero_pow hn.ne'] at z

theorem gcd_maybe {v q : ℕ} (hq : q.Prime) : v.gcd q ∈ [1,q] := by
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right v q) with h|h <;> simp [h]

private abbrev Row := ℕ × List ℕ

private def modulus (L : List Row) : ℕ := (L.map Prod.fst).prod

private def vals : List Row → List ℕ
  | [] => [1]
  | (_,opts)::rs => opts.flatMap fun a => (vals rs).map (a*·)

private def separate : List Row → Bool
  | [] => true
  | (q,_)::rs => decide (q.Coprime (modulus rs)) && separate rs

theorem gcd_mem (v : ℕ) (L : List Row) (cop : separate L=true)
    (loc : ∀ row∈L, v.gcd row.1∈row.2) : v.gcd (modulus L) ∈ vals L := by
  induction L with
  | nil => simp [modulus,vals]
  | cons row rs ih =>
    obtain ⟨q,opts⟩ := row
    simp only [separate,Bool.and_eq_true,decide_eq_true_eq] at cop
    have first := loc (q,opts) (by simp)
    have rest := ih cop.2 (fun r hr => loc r (List.mem_cons_of_mem _ hr))
    simp only [modulus,List.map_cons,List.prod_cons] at *
    rw [cop.1.gcd_mul]
    exact List.mem_flatMap.mpr ⟨_,first,List.mem_map.mpr ⟨_,rest,rfl⟩⟩

theorem level_constraint {p k j n : ℕ} (hp : p.Prime) (jk : j<k) (b : Bool)
    (shape : (b=true ∧ n=1) ∨ (b=false ∧ (n=1 ∨ n=2)))
    (pass : (32*p^k)^4-1 ∣ 2^(32*p^k)-1) :
    let m := value b n (32*p^k)
    let K := p^(j+1)
    m.gcd (2^(32*p^j)-1) % K = (if b then K-1 else 1) % K := by
  let x:=32*p^k
  let K:=p^(j+1)
  have xp : 0<x := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have kp : 0<K := pow_pos hp.pos _
  have xd : K∣x := (pow_dvd_pow p jk).trans (dvd_mul_left _ _)
  have z := Nat.modEq_zero_iff_dvd.mpr xd
  have fac : (x-1)*(x+1)*(x^2+1)=x^4-1 := by
    have h : 1≤x^4 := one_le_pow₀ xp
    zify [xp,h]; ring
  have prod : (x-1)*(x+1)*(x^2+1)∣2^x-1 := fac ▸ pass
  have posn : 0<n := by rcases shape with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide
  have dv : value b n x∣2^x-1 := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · simpa [value] using ((dvd_mul_right (x-1) (x+1)).trans (dvd_mul_right _ (x^2+1))).trans prod
    · simpa [value] using ((dvd_mul_left (x+1) (x-1)).trans (dvd_mul_right _ (x^2+1))).trans prod
    · simpa [value] using (dvd_mul_left (x^2+1) _).trans prod
  have eq := HaslerAurifeuillean.exact_level (t:=32) hp jk.le
    (no_base hp (by decide : 0<32) (by omega : 0<k) posn b) dv
  change (value b n x).gcd (2^(32*p^j)-1)%K=_
  rw [←show value b n x%K=(value b n x).gcd (2^(32*p^j)-1)%K from eq]
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
  · simp only [value,if_true,pow_one]
    change x-1 ≡ K-1 [MOD K]
    exact Nat.ModEq.add_right_cancel' 1 (by
      simpa only [Nat.sub_add_cancel xp,Nat.sub_add_cancel kp] using
        z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl K)).symm)
  · change x^1+1 ≡ 1 [MOD K]
    simpa only [pow_one,zero_add] using z.add_right 1
  · change x^2+1 ≡ 1 [MOD K]
    simpa only [zero_pow (by decide : 2≠0),zero_add] using (z.pow 2).add_right 1

end HaslerPrimePowerGcdSieve

namespace HaslerPrimePowerGcdSieve
open HaslerOrderCertificates

private def localOpts (b : Bool) (p h a n q e : ℕ) : List ℕ :=
  if q=p ∨ q=p^2 then [1]
  else
    let B:=binaryPow ((32:ZMod q)*binaryPow (p:ZMod q) a) n
    let S:=binaryPow (p:ZMod q) (h*n*e)
    if S=1 ∧ binaryPow B e≠binaryPow (target b q) e then [1]
    else if binaryPow (p:ZMod q) (h*n)=1 ∧ B=target b q then [q]
    else [1,q]

theorem local_sound {p k h a n q e : ℕ} (b : Bool) (hp : p.Prime) (hk : 0<k)
    (hn : 0<n) (res : k%h=a) (prime : q=p^2 ∨ q.Prime) :
    (value b n (32*p^k)).gcd q ∈ localOpts b p h a n q e := by
  have no := no_base hp (by decide : 0<32) hk hn b
  have base := (hp.coprime_iff_not_dvd.mpr no).symm
  simp only [localOpts]
  split_ifs with first bad yes
  · rcases first with rfl|rfl
    · simpa using base.gcd_eq_one
    · simpa using (base.pow_right 2).gcd_eq_one
  · have hq:=prime.resolve_left (fun eq => first (Or.inr eq))
    simp only [binaryPow_eq] at bad
    have nh:=impossible b (Nat.mul_pos (by decide : 0<32) (pow_pos hp.pos _)) res bad.1 bad.2
    simpa using (hq.coprime_iff_not_dvd.mpr nh).symm.gcd_eq_one
  · simp only [binaryPow_eq] at yes
    have hit:=forced b (Nat.mul_pos (by decide : 0<32) (pow_pos hp.pos _)) res yes.1 yes.2
    simpa using Nat.gcd_eq_right hit
  · exact gcd_maybe (prime.resolve_left (fun eq => first (Or.inr eq)))

private def rowsFor (b : Bool) (p h a n : ℕ) (spec : List (ℕ×ℕ)) : List Row :=
  spec.map fun (q,e) => (q,localOpts b p h a n q e)

theorem certificate {p k h a n j : ℕ} (b : Bool) (hp : p.Prime) (jk : j<k)
    (res : k%h=a) (shape : (b=true ∧ n=1) ∨ (b=false ∧ (n=1 ∨ n=2)))
    (spec : List (ℕ×ℕ))
    (prime : ∀ qe∈spec, qe.1=p^2 ∨ qe.1.Prime)
    (cop : separate (rowsFor b p h a n spec)=true)
    (fac : modulus (rowsFor b p h a n spec)=2^(32*p^j)-1)
    (bad : ∀ v∈vals (rowsFor b p h a n spec),
        v%p^(j+1) ≠ (if b then p^(j+1)-1 else 1)%p^(j+1)) :
    ¬(32*p^k)^4-1∣2^(32*p^k)-1 := by
  intro pass
  have hn : 0<n := by rcases shape with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide
  have h:=gcd_mem (value b n (32*p^k)) (rowsFor b p h a n spec) cop (by
    intro row mem
    obtain ⟨⟨q,e⟩,hm,rfl⟩:=List.mem_map.mp mem
    exact local_sound b hp (by omega) hn res (prime _ hm))
  rw [fac] at h
  exact bad _ h (level_constraint hp jk b shape pass)

end HaslerPrimePowerGcdSieve

namespace HaslerThirtyTwo
open HaslerPrimePowerGcdSieve

private theorem prime3 : Nat.Prime 3 := by norm_num1
private theorem prime5 : Nat.Prime 5 := by norm_num1
private theorem prime7 : Nat.Prime 7 := by norm_num1
private theorem prime13 : Nat.Prime 13 := by norm_num1
private theorem prime17 : Nat.Prime 17 := by norm_num1
private theorem prime97 : Nat.Prime 97 := by norm_num1
private theorem prime193 : Nat.Prime 193 := by norm_num1
private theorem prime241 : Nat.Prime 241 := by norm_num1
private theorem prime257 : Nat.Prime 257 := by norm_num1
private theorem prime673 : Nat.Prime 673 := by norm_num1
private theorem prime65537 : Nat.Prime 65537 := by norm_num1
private theorem prime22253377 : Nat.Prime 22253377 := by norm_num1

private def known : List ℕ := [3,5,7,13,17,97,193,241,257,673,65537,22253377]

private theorem primeOfKnown (q : ℕ) (h : q∈known) : q.Prime := by
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact prime3
    | exact prime5
    | exact prime7
    | exact prime13
    | exact prime17
    | exact prime97
    | exact prime193
    | exact prime241
    | exact prime257
    | exact prime673
    | exact prime65537
    | exact prime22253377

private theorem factorPrimes {p : ℕ} {spec : List (ℕ×ℕ)}
    (h : ∀ qe∈spec, qe.1=p^2 ∨ qe.1∈known) : ∀ qe∈spec, qe.1=p^2 ∨ qe.1.Prime :=
  fun qe hm => (h qe hm).imp_right (primeOfKnown _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class0 {k : ℕ} (hp : Nat.Prime 3) (hk : 1<k) (r : k%8=5) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=1) true hp hk r (by decide) [(9,0),(5,1),(7,3),(13,3),(17,2),(97,6),(193,2),(241,15),(257,32),(673,21),(65537,8192),(22253377,1390836)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class1 {k : ℕ} (hp : Nat.Prime 3) (hk : 1<k) (r : k%24=1) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=2) false hp hk r (by decide) [(9,0),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,5),(257,16),(673,7),(65537,4096),(22253377,231806)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class2 {k : ℕ} (hp : Nat.Prime 3) (hk : 1<k) (r : k%24=9) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=1) true hp hk r (by decide) [(9,0),(5,1),(7,1),(13,1),(17,2),(97,2),(193,2),(241,5),(257,32),(673,7),(65537,8192),(22253377,463612)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class3 {k : ℕ} (hp : Nat.Prime 3) (hk : 1<k) (r : k%24=17) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=1) true hp hk r (by decide) [(9,0),(5,1),(7,1),(13,1),(17,2),(97,2),(193,2),(241,5),(257,32),(673,7),(65537,8192),(22253377,463612)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class4 {k : ℕ} (hp : Nat.Prime 3) (hk : 0<k) (r : k%16=10) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=2) false hp hk r (by decide) [(3,0),(5,1),(17,1),(257,8),(65537,2048)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class5 {k : ℕ} (hp : Nat.Prime 3) (hk : 0<k) (r : k%256=16) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=2) false hp hk r (by decide) [(3,0),(5,1),(17,1),(257,1),(65537,128)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class6 {k : ℕ} (hp : Nat.Prime 3) (hk : 0<k) (r : k%65536=51200) :
    ¬(32*3^k)^4-1∣2^(32*3^k)-1 := by
  apply certificate (n:=2) false hp hk r (by decide) [(3,0),(5,1),(17,1),(257,1),(65537,1)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class7 {k : ℕ} (hp : Nat.Prime 11) (hk : 0<k) (r : k%65536=14336) :
    ¬(32*11^k)^4-1∣2^(32*11^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,1),(65537,1)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class8 {k : ℕ} (hp : Nat.Prime 43) (hk : 0<k) (r : k%8=5) :
    ¬(32*43^k)^4-1∣2^(32*43^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,32),(65537,8192)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class9 {k : ℕ} (hp : Nat.Prime 43) (hk : 0<k) (r : k%256=240) :
    ¬(32*43^k)^4-1∣2^(32*43^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,1),(65537,256)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class10 {k : ℕ} (hp : Nat.Prime 331) (hk : 0<k) (r : k%65536=14336) :
    ¬(32*331^k)^4-1∣2^(32*331^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,1),(65537,1)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class11 {k : ℕ} (hp : Nat.Prime 643) (hk : 0<k) (r : k%16=5) :
    ¬(32*643^k)^4-1∣2^(32*643^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,1),(65537,4096)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem class12 {k : ℕ} (hp : Nat.Prime 715827883) (hk : 0<k) (r : k%32=5) :
    ¬(32*715827883^k)^4-1∣2^(32*715827883^k)-1 := by
  apply certificate (n:=1) false hp hk r (by decide) [(3,1),(5,1),(17,1),(257,1),(65537,1)]
  · exact factorPrimes (by decide +kernel)
  all_goals decide +kernel

theorem fails (p k : ℕ) (hp : p.Prime) (odd : p≠2) (hk : k≠0) :
    ¬(32*p^k)^4-1 ∣ 2^(32*p^k)-1 := by
  intro hit
  have classes:=OMA.R_oeis_a000215_R2_H4_R1.thirtytwo_prime_power p k hp odd hk hit
  rcases classes with ⟨rfl,r|r|r|r⟩|⟨rfl,r⟩|⟨rfl,r|r⟩|⟨rfl,r⟩|⟨rfl,r⟩|⟨rfl,r⟩
  · by_cases one : k=1
    · subst k; exact (by decide +kernel : ¬(32*3^1)^4-1∣2^(32*3^1)-1) hit
    have big : 1<k := by omega
    have split : k%8=5 ∨ k%24=1 ∨ k%24=9 ∨ k%24=17 := by omega
    rcases split with h|h|h|h
    · exact class0 hp big h hit
    · exact class1 hp big h hit
    · exact class2 hp big h hit
    · exact class3 hp big h hit
  · exact class4 hp (by omega) r hit
  · exact class5 hp (by omega) r hit
  · exact class6 hp (by omega) r hit
  · exact class7 hp (by omega) r hit
  · exact class8 hp (by omega) r hit
  · exact class9 hp (by omega) r hit
  · exact class10 hp (by omega) r hit
  · exact class11 hp (by omega) r hit
  · exact class12 hp (by omega) r hit

end HaslerThirtyTwo

end FermatThirtyTwoProof

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1.H2 := by
  intro x _ _ _ _ _ _ _ _ single
  obtain ⟨p,k,hp,odd,hk,rfl⟩ := single
  exact FermatThirtyTwoProof.HaslerThirtyTwo.fails p k hp odd hk
