import Mathlib

/-! Large prime-power obstructions for a window in a central binomial coefficient. -/
namespace PrimePowerWindow

private theorem digit_identity (p n : ℕ) (hp : p.Prime) :
    (p-1)*n.centralBinom.factorization p + (p.digits (2*n)).sum = 2*(p.digits n).sum := by
  have fac := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega, ← Nat.centralBinom_eq_two_mul_choose] at fac
  have h := congrArg (fun x : ℕ => x.factorization p) fac
  simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_ne_zero _)
      (Nat.factorial_ne_zero _), Finsupp.add_apply] at h
  have h1 := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have h2 := Nat.sub_one_mul_factorization_factorial (n:=2*n) hp
  have h1' : (p-1)*(n.factorial.factorization p) + (p.digits n).sum = n := by
    rw [h1,Nat.sub_add_cancel (Nat.digit_sum_le _ _)]
  have h2' : (p-1)*((2*n).factorial.factorization p) + (p.digits (2*n)).sum = 2*n := by
    rw [h2,Nat.sub_add_cancel (Nat.digit_sum_le _ _)]
  have eq := congrArg (fun z : ℕ => (p-1)*z) h
  simp only [Nat.mul_add] at eq
  omega

private theorem digits_adjoin (p a n : ℕ) (hp : p.Prime) (ha : a<p) :
    (p.digits (a+p*n)).sum = a+(p.digits n).sum := by
  by_cases h : a≠0 ∨ n≠0
  · rw [Nat.digits_add p hp.one_lt a n ha h,List.sum_cons]
  · push Not at h
    simp [h.1,h.2]

private theorem strip_one (p a n : ℕ) (hp : p.Prime) (ha : 2*a<p) :
    (a+p*n).centralBinom.factorization p=n.centralBinom.factorization p := by
  have h := digit_identity p (a+p*n) hp
  rw [show 2*(a+p*n) = 2*a+p*(2*n) by ring, digits_adjoin _ _ _ hp ha,
      digits_adjoin _ _ _ hp (by omega)] at h
  have h0 := digit_identity p n hp
  have : (p-1)*(a+p*n).centralBinom.factorization p = (p-1)*n.centralBinom.factorization p := by omega
  exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega) this

/-- Low digits entirely below the first carry can be discarded. -/
theorem strip_power (p i e q : ℕ) (hp : p.Prime) (hi : 2*i<p) (he : 0<e) :
    (i+p^e*q).centralBinom.factorization p=q.centralBinom.factorization p := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ',Nat.mul_assoc,strip_one p i _ hp hi]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    simpa using (strip_one p 0 (p^e*q) hp (by simpa using hp.pos)).trans (ih (by omega))

/-- If p^e divides both n−i and the central binomial coefficient, and
p exceeds 2i, then its square cannot exceed twice n−i. -/
theorem prime_power_obstruction (n i p e : ℕ) (hp : p.Prime) (hi : 2*i<p)
    (hin : i<n) (he : 0<e) (hterm : p^e ∣ n-i) (hpay : p^e ∣ n.centralBinom) :
    (p^e)^2 ≤ 2*(n-i) := by
  obtain ⟨q,hq⟩ := hterm
  have eq : n=i+p^e*q := by omega
  have paid := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hpay
  rw [eq,strip_power p i e q hp hi he] at paid
  have qpos : q≠0 := by intro h; simp [h] at hq; omega
  have bound : p^e ≤ 2*q := calc
    p^e ≤ p^q.centralBinom.factorization p := Nat.pow_le_pow_right hp.pos paid
    _ ≤ 2*q := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
  rw [hq,pow_two]
  nlinarith [Nat.mul_le_mul_left (p^e) bound]

/-- For every odd prime the obstruction is attained at the first possible
multiple: take n-i = p^e (p^e+1)/2. Both p-adic valuations are exactly e. -/
theorem first_paid_prime_power (p e i : ℕ) (hp : p.Prime) (odd : p≠2)
    (he : 0<e) (hi : 2*i<p) :
    ∃ n : ℕ, i<n ∧ 2*(n-i)=p^e*(p^e+1) ∧
      (n-i).factorization p=e ∧ n.centralBinom.factorization p=e ∧
      ∀ m : ℕ, i < m → p ^ e ∣ (m - i) → p ^ e ∣ m.centralBinom → n ≤ m := by
  obtain ⟨r,hr⟩ := (hp.odd_of_ne_two odd).pow (n:=e)
  have pd : p ∣ p^e := dvd_pow_self p he.ne'
  have p3 : 2<p := by have := hp.two_le; omega
  have powbig : p≤p^e := by
    simpa using (Nat.pow_le_pow_right hp.pos he : p^1≤p^e)
  have rpos : r ≠ 0 := by omega
  have hr0 : ¬p ∣ r := by
    intro h
    have h0 : p ∣ 2*r := dvd_mul_of_dvd_right h _
    have h1 : p ∣ 2*r+1 := by simpa only [← hr] using pd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h0).mpr h1)
  have hr1 : ¬p ∣ r+1 := by
    intro h
    have h0 : p ∣ 2*(r+1) := dvd_mul_of_dvd_right h _
    have pair : 2*(r+1)=p^e+1 := by omega
    rw [pair] at h0
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right pd).mpr h0)
  have chooseId : (r+1).centralBinom=2*(p^e).choose r := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,← Nat.add_assoc,
      Nat.choose_succ_succ' (r+1+r) r,Nat.choose_symm_add,← two_mul]
    rw [show r+1+r=p^e by omega]
  have cp : 0<(p^e).choose r := Nat.choose_pos (by omega)
  have ex : (r+1).centralBinom.factorization p=e := by
    rw [chooseId,Nat.factorization_mul (by decide) cp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt p3,zero_add,
      Nat.factorization_choose_prime_pow hp (by omega) rpos,Nat.factorization_eq_zero_of_not_dvd hr0,
      Nat.sub_zero]
  let n := i+p^e*(r+1)
  have sub : n-i=p^e*(r+1) := by dsimp [n]; omega
  have hpos : 0<p^e*(r+1) := by positivity
  refine ⟨n,by dsimp [n]; omega,?_,?_,?_,?_⟩
  · rw [sub,show p^e+1=2*(r+1) by omega]; ring
  · rw [sub,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hr1,add_zero]
  · exact (strip_power p i e (r+1) hp hi he).trans ex
  · intro m hm ht hc
    have bound := prime_power_obstruction m i p e hp hi hm he ht hc
    obtain ⟨q,hq⟩ := ht
    rw [hq,pow_two,show 2*(p^e*q)=p^e*(2*q) by ring] at bound
    have pq := Nat.le_of_mul_le_mul_left bound (pow_pos hp.pos _)
    have qr : r+1≤q := by omega
    have size := Nat.mul_le_mul_left (p^e) qr
    dsimp [n]
    omega

end PrimePowerWindow

namespace PrimePowerWindow
open Finset

/-- Carries visible up to p^r persist throughout the residue class. -/
theorem transport_small_carries (p r a n : ℕ) (hp : p.Prime)
    (same : a ≡ n [MOD p^r]) (small : a+a < p^(r+1)) :
    a.centralBinom.factorization p ≤ n.centralBinom.factorization p := by
  classical
  let b := max (r+1) (Nat.log p (n+n)+1)
  have h1 : Nat.log p (a+a)<r+1 := Nat.log_lt_of_lt_pow' (by omega) small
  have h2 : Nat.log p (n+n)<b := by dsimp [b]; omega
  simp only [Nat.centralBinom_eq_two_mul_choose,two_mul]
  rw [Nat.factorization_choose' hp h1,Nat.factorization_choose' hp h2]
  apply card_le_card
  intro j hj
  obtain ⟨hj,carry⟩ := mem_filter.mp hj
  obtain ⟨j1,jr⟩ := mem_Ico.mp hj
  have congr : a%p^j = n%p^j := same.of_dvd (pow_dvd_pow _ (by omega))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨j1,lt_of_lt_of_le jr (le_max_left ..)⟩,congr ▸ carry⟩

/-- One arithmetic progression simultaneously pays any prescribed finite
collection of odd prime powers at their chosen shifts. There may be other
prime factors of the window that the progression does not control. -/
theorem simultaneous_prime_powers (S : Finset ℕ) (e i : ℕ → ℕ)
    (ok : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ 0<e p ∧ 2*i p<p) :
    let M := ∏ p ∈ S, p^(2*e p)
    ∃ a < M, ∀ t : ℕ, ∀ p ∈ S,
      p^(e p) ∣ a+M*t-i p ∧ p^(e p) ∣ (a+M*t).centralBinom := by
  classical
  let F := fun p : ℕ => p^(2*e p)
  let M := ∏ p ∈ S, F p
  choose seed spec using fun p (hpS : p∈S) =>
    first_paid_prime_power p (e p) (i p) (ok p hpS).1 (ok p hpS).2.1 (ok p hpS).2.2.1
      (ok p hpS).2.2.2
  let A := fun p => if h:p∈S then seed p h else 0
  have pos (p) (hp : p∈S) : F p ≠ 0 := pow_ne_zero _ (ok p hp).1.ne_zero
  have cop : Set.Pairwise (S:Set ℕ) (fun p q => (F p).Coprime (F q)) :=
    fun p hp q hq ne => Nat.coprime_pow_primes _ _ (ok p hp).1 (ok q hq).1 ne
  let crt := Nat.chineseRemainderOfFinset A F S pos cop
  refine ⟨crt.val,Nat.chineseRemainderOfFinset_lt_prod A F pos cop,?_⟩
  intro t p hp
  let n := crt.val+M*t
  let P := p^(e p)
  obtain ⟨hprime,hodd,ep,ip⟩ := ok p hp
  obtain ⟨hI,hseed,hval,hpaid,_⟩ := spec p hp
  have same : n ≡ seed p hp [MOD F p] := by
    have dvdM : F p ∣ M := dvd_prod_of_mem F hp
    have dz : M*t ≡ 0 [MOD F p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvdM t)
    simpa [n,A,hp] using (crt.property p hp).add dz
  have Pp : p ≤ P := by simpa [P] using (Nat.pow_le_pow_right hprime.pos ep : p^1≤p^e p)
  have p3 : 3≤p := by have := hprime.two_le; omega
  have size : seed p hp + seed p hp < p^(2*e p+1) := by
    rw [pow_succ,show 2*e p=e p*2 by omega,pow_mul]
    change _ < P^2*p
    change 2*(seed p hp-i p)=P*(P+1) at hseed
    have hlin : 2*(seed p hp-i p) + 2*i p = 2*seed p hp := by omega
    nlinarith [Nat.mul_le_mul_left (P^2) p3]
  have low := transport_small_carries p (2*e p) (seed p hp) n hprime same.symm size
  have pseed : P ∣ seed p hp-i p := (hprime.pow_dvd_iff_le_factorization (by omega)).mpr hval.ge
  have sameSmall : n ≡ seed p hp [MOD P] := same.of_dvd (pow_dvd_pow p (by omega))
  have shift : i p ≡ seed p hp [MOD P] := (Nat.modEq_iff_dvd' hI.le).mpr pseed
  exact ⟨(shift.trans sameSmall.symm).dvd', (hprime.pow_dvd_iff_le_factorization
    (Nat.centralBinom_ne_zero n)).mpr (hpaid.ge.trans low)⟩

end PrimePowerWindow

namespace PrimePowerWindow

private def ones (n : ℕ) := ((2:ℕ).digits n).sum

private theorem ones_bit (b n : ℕ) (hb : b<2) :
    ones (b+2*n) = b+ones n := digits_adjoin 2 b n Nat.prime_two hb

private theorem binary_valuation (n : ℕ) : n.centralBinom.factorization 2 = ones n := by
  have h := digit_identity 2 n Nat.prime_two
  have d := ones_bit 0 n (by decide)
  simp only [zero_add,ones] at d
  simp only [Nat.reduceSub,one_mul,d] at h
  change _ = ((2:ℕ).digits n).sum
  omega

private theorem ones_size (n : ℕ) : 2^ones n ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · simp [zero,ones]
    have smaller : 2 ^ ones (n/2) ≤ n/2+1 := ih (n/2) (by omega)
    have bit : n%2<2 := Nat.mod_lt _ (by decide)
    have hd := ones_bit (n%2) (n/2) bit
    rw [Nat.mod_add_div] at hd
    rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
    · rw [hd,a,zero_add]; omega
    · rw [hd,a,pow_add]; simp only [pow_one]; omega

private theorem ones_mersenne (e : ℕ) : ones (2^e-1) = e := by
  induction e with
  | zero => simp [ones]
  | succ e ih =>
    have pos : 0<(2:ℕ)^e := by positivity
    rw [pow_succ,show 2^e*2-1=1+2*(2^e-1) by omega,ones_bit 1 _ (by decide),ih]
    omega

private theorem ones_split (e i q : ℕ) (hi : i<2^e) :
    ones (i+2^e*q) = ones i + ones q := by
  induction e generalizing i with
  | zero =>
    have z : i=0 := by simpa using hi
    simp [z,ones]
  | succ e ih =>
    rw [pow_succ'] at hi ⊢
    have sm : i/2 < 2^e := by omega
    have bit := Nat.mod_lt i (by decide : 0<2)
    have dig := ones_bit (i%2) (i/2) bit
    rw [Nat.mod_add_div] at dig
    have expand : i+(2*2^e)*q = i%2+2*(i/2+2^e*q) := by
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div,Nat.mul_assoc]
    rw [expand,ones_bit _ _ bit,ih _ sm,dig,Nat.add_assoc]

/-- For any low block i < 2^e, the first larger n for which 2^e divides
n-i and 2^s divides the central binomial coefficient. The minimal positive high
block is all ones, except when the low block already supplies the requested carries. -/
theorem first_binary_with_demand (e i s : ℕ) (hi : i<2^e) :
    let h := s - ((2:ℕ).digits i).sum
    let q := max 1 (2^h-1)
    IsLeast {n : ℕ | i<n ∧ 2^e ∣ n-i ∧ 2^s ∣ n.centralBinom} (i+2^e*q) := by
  let h := s-ones i
  let q := max 1 (2^h-1)
  change IsLeast _ (i+2^e*q)
  have qp : 0<q := by dsimp [q]; omega
  have expPos : 0<(2:ℕ)^e := by positivity
  have enough : h ≤ ones q := by
    by_cases hz : h=0
    · omega
    have ge : 2≤(2:ℕ)^h := by
      simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega))
    rw [show q=2^h-1 by dsimp [q]; omega,ones_mersenne]
  have add : s ≤ ones i + ones q := by dsimp [h] at enough; omega
  constructor
  · refine ⟨by have := Nat.mul_pos expPos qp; omega,by simp,?_⟩
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rwa [binary_valuation,ones_split e i q hi]
  · intro m hm
    obtain ⟨lt,div,paid⟩ := hm
    obtain ⟨u,hu⟩ := div
    have eq : m=i+2^e*u := by omega
    have val := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp paid
    rw [eq,binary_valuation,ones_split e i u hi] at val
    have minOnes : h≤ones u := by dsimp [h]; omega
    have bound := (Nat.pow_le_pow_right (by decide : 0<2) minOnes).trans (ones_size u)
    have up : 0<u := by
      by_contra! a
      obtain rfl : u=0 := by omega
      simp at hu
      omega
    have qu : q≤u := by dsimp [q]; omega
    exact eq ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ qu) _
end PrimePowerWindow

namespace PrimePowerWindow
private theorem block_digits (p e i q : ℕ) (hp : p.Prime) (hi : i<p^e) :
    (p.digits (i+p^e*q)).sum = (p.digits i).sum + (p.digits q).sum := by
  by_cases z : q=0
  · simp [z]
  have len := (Nat.digits_length_le_iff hp.one_lt i).mpr hi
  have join := Nat.digits_append_zeroes_append_digits (b:=p) (n:=i)
    (k:=e-(p.digits i).length) hp.one_lt (Nat.pos_of_ne_zero z)
  rw [Nat.add_sub_of_le len] at join
  rw [← join]
  simp

private theorem digit_increment (p n : ℕ) (hp : p.Prime) :
    (p-1)*(n+1).factorization p + (p.digits (n+1)).sum = (p.digits n).sum+1 := by
  have fac (m : ℕ) : (p-1)*m.factorial.factorization p + (p.digits m).sum = m := by
    rw [Nat.sub_one_mul_factorization_factorial hp,Nat.sub_add_cancel (Nat.digit_sum_le _ _)]
  have base := fac n
  have next := fac (n+1)
  rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply,Nat.mul_add] at next
  simp only [Nat.succ_eq_add_one] at next
  omega

/-- Splitting n above its lowest e base-p digits. If doubling the low block
overflows, the incoming carry contributes the valuation of 2q+1 upstairs. -/
theorem block_valuation (p e i q : ℕ) (hp : p.Prime) (hi : i<p^e) :
    (i+p^e*q).centralBinom.factorization p =
      i.centralBinom.factorization p + q.centralBinom.factorization p +
      (if 2*i<p^e then 0 else (2*q+1).factorization p) := by
  have w := digit_identity p (i+p^e*q) hp
  have u := digit_identity p i hp
  have v := digit_identity p q hp
  rw [block_digits p e i q hp hi] at w
  by_cases lo : 2*i<p^e
  · rw [if_pos lo,add_zero]
    rw [show 2*(i+p^e*q) = 2*i+p^e*(2*q) by ring,block_digits p e _ _ hp lo] at w
    apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by have := hp.two_le; omega)
    rw [Nat.mul_add]; omega
  · rw [if_neg lo]
    let r := 2*i-p^e
    have re : 2*i=r+p^e := by dsimp [r]; omega
    have rl : r<p^e := by dsimp [r]; omega
    have digone := block_digits p e r 1 hp rl
    have one : p.digits 1 = [1] := Nat.digits_of_lt p 1 (by decide) hp.one_lt
    simp only [Nat.mul_one,one,List.sum_cons,List.sum_nil,add_zero] at digone
    rw [re,digone] at u
    have eq : 2*(i+p^e*q)=r+p^e*(2*q+1) := by
      calc
        2*(i+p^e*q) = 2*i+p^e*(2*q) := by ring
        _ = r+p^e*(2*q+1) := by rw [re]; ring
    rw [eq,block_digits p e _ _ hp rl] at w
    have inc := digit_increment p (2*q) hp
    apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by have := hp.two_le; omega)
    simp only [Nat.mul_add]; omega

private theorem overflow_bound (p q : ℕ) (hp : p.Prime) (hq : 0<q) :
    p^(q.centralBinom.factorization p+(2*q+1).factorization p) ≤ 2*q+1 := by
  by_cases dm : p ∣ 2*q+1
  · have unit : ¬ p ∣ q+1 := by
      intro d
      have d2 : p ∣ 2*(q+1) := dvd_mul_of_dvd_right d _
      have sub := Nat.dvd_sub d2 dm
      rw [show 2*(q+1)-(2*q+1)=1 by omega] at sub
      exact hp.not_dvd_one sub
    have id := Nat.add_one_mul_choose_eq (2*q) q
    rw [← Nat.centralBinom_eq_two_mul_choose] at id
    have fact := congrArg (fun x : ℕ => x.factorization p) id
    simp only [Nat.factorization_mul (by omega : 2*q+1≠0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (Nat.choose_pos (by omega : q+1≤2*q+1)).ne' (Nat.succ_ne_zero q),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd unit,add_zero] at fact
    rw [Nat.add_comm, fact]
    exact Nat.pow_factorization_choose_le (by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd dm,add_zero,Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.pow_factorization_choose_le (by omega : 0<2*q)).trans (by omega)

private theorem upper_seed (p h : ℕ) (hp : p.Prime) (odd : p≠2) (hh : 0<h) :
    (((p^h+1)/2).centralBinom).factorization p=h := by
  obtain ⟨n,_,eq,_,nv,_⟩ := first_paid_prime_power p h 0 hp odd hh (by simpa using hp.pos)
  simp only [Nat.sub_zero] at eq
  obtain ⟨r,hr⟩ := (hp.odd_of_ne_two odd).pow (n:=h)
  have even : p^h+1=2*(r+1) := by omega
  have nq : n=0+p^h*(r+1) := by rw [even] at eq; nlinarith
  rw [nq,strip_power p 0 h _ hp (by simpa using hp.pos) hh] at nv
  rwa [even, Nat.mul_div_cancel_left _ (by decide : 0<2)]

/-- Fix a low block i and prescribe any valuation s, independently of the
block length e. This gives the least n>i in the residue class getting s
copies of the odd prime in the central binomial coefficient. -/
theorem first_odd_with_demand (p e i s : ℕ) (hp : p.Prime) (odd : p≠2) (hi : i<p^e) :
    let h := s-i.centralBinom.factorization p
    let q := max 1 ((p^h + (if 2*i<p^e then 1 else 0))/2)
    IsLeast {n : ℕ | i<n ∧ p^e ∣ n-i ∧ p^s ∣ n.centralBinom} (i+p^e*q) := by
  let h := s-i.centralBinom.factorization p
  let c := if 2*i<p^e then 1 else 0
  let q := max 1 ((p^h+c)/2)
  change IsLeast _ (i+p^e*q)
  have qp : 0<q := by dsimp [q]; omega
  have pp : 0<p^e := pow_pos hp.pos _
  obtain ⟨r,hr⟩ := (hp.odd_of_ne_two odd).pow (n:=h)
  have target : s≤(i+p^e*q).centralBinom.factorization p := by
    rw [block_valuation _ _ _ _ hp hi]
    by_cases hz : h=0
    · dsimp [h] at hz; omega
    have hh : 0<h := Nat.pos_of_ne_zero hz
    have big : p≤p^h := by simpa using (Nat.pow_le_pow_right hp.pos hh : p^1≤p^h)
    have p3 : 3≤p := by have := hp.two_le; omega
    by_cases low : 2*i<p^e
    · have ec : c=1 := if_pos low
      have val := upper_seed p h hp odd hh
      have eq : q=(p^h+1)/2 := by dsimp [q]; rw [ec]; omega
      rw [if_pos low,add_zero, eq,val]
      dsimp [h]; omega
    · have ec : c=0 := if_neg low
      have eq : 2*q+1=p^h := by dsimp [q]; rw [ec]; omega
      rw [if_neg low,eq,Nat.factorization_pow_self hp]
      dsimp [h]; omega
  constructor
  · exact ⟨by have := Nat.mul_pos pp qp; omega,by simp,
       (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr target⟩
  · intro m hm
    obtain ⟨lt,div,paid⟩ := hm
    obtain ⟨u,hu⟩ := div
    have eq : m=i+p^e*u := by omega
    have up : 0<u := by
      by_contra! z
      obtain rfl : u=0 := by omega
      simp at hu
      omega
    have val := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp paid
    rw [eq,block_valuation _ _ _ _ hp hi] at val
    have bound : (p^h+c)/2≤u := by
      by_cases low : 2*i<p^e
      · rw [if_pos low,add_zero] at val
        have v : h≤u.centralBinom.factorization p := by dsimp [h]; omega
        have b := Nat.pow_le_pow_right hp.pos v
        rw [Nat.centralBinom_eq_two_mul_choose] at b
        have upper := b.trans (Nat.pow_factorization_choose_le (by omega : 0<2*u))
        rw [show c=1 from if_pos low]; omega
      · rw [if_neg low] at val
        have v : h≤u.centralBinom.factorization p+(2*u+1).factorization p := by dsimp [h]; omega
        have upper := (Nat.pow_le_pow_right hp.pos v).trans (overflow_bound p u hp up)
        rw [show c=0 from if_neg low]; omega
    have qu : q≤u := by dsimp [q]; omega
    exact eq ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ qu) _
end PrimePowerWindow

namespace PrimePowerWindow
open Finset


private theorem exact_shift_from_residue {p e i n : ℕ} (hp : p.Prime) (hi : i<n)
    (h : i+p^e ≡ n [MOD p^(e+1)]) : (n-i).factorization p=e := by
  have initial : i ≡ i+p^e [MOD p^e] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr (by simp)
  have pay : p^e ∣ n-i := (initial.trans (h.of_dvd (pow_dvd_pow p (Nat.le_succ e)))).dvd'
  have nz := Nat.sub_ne_zero_of_lt hi
  apply le_antisymm _ ((hp.pow_dvd_iff_le_factorization nz).mp pay)
  apply Nat.le_of_lt_succ
  by_contra! higher
  have extra := (hp.pow_dvd_iff_le_factorization nz).mpr higher
  have bad := (((Nat.modEq_iff_dvd' hi.le).mpr extra).trans h.symm).dvd'
  rw [Nat.add_sub_cancel_left] at bad
  exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)).not_ge
    (Nat.le_of_dvd (pow_pos hp.pos _) bad)

private theorem high_block_supplies {p d a s : ℕ} (hp : p.Prime) (hl : a<p^d) :
    s≤(a+p^d*(p^s-1)).centralBinom.factorization p := by
  have dvd := Nat.succ_dvd_centralBinom (p^s-1)
  rw [Nat.sub_add_cancel (pow_pos hp.pos _)] at dvd
  have paid := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp dvd
  rw [block_valuation _ _ _ _ hp hl]
  omega

/-- A finite set of distinct primes may be given arbitrary shifts, arbitrary
exact valuations of the shifted integers, and independent lower bounds for
the binomial valuations. A whole positive arithmetic progression realizes
them simultaneously. -/
theorem prescribed_window_progression (S : Finset ℕ) (i e s : ℕ → ℕ)
    (prime : ∀ p ∈ S, p.Prime) :
    ∃ a M : ℕ, 0<M ∧ ∀ t : ℕ, ∀ p ∈ S,
      i p<a+M*t ∧ (a+M*t-i p).factorization p=e p ∧
      p^(s p) ∣ (a+M*t).centralBinom := by
  classical
  let low := fun p => i p+p^(e p)
  let d := fun p => max (e p+1) (Nat.log p (low p)+1)
  let u := fun p => p^(s p)-1
  let w := fun p => low p+p^(d p)*u p
  let r := fun p => max (d p) (Nat.log p (w p+w p)+1)
  let F := fun p => p^(r p)
  let M := ∏ p ∈ S, F p
  have nz (p) (hp : p∈S) : F p≠0 := pow_ne_zero _ (prime p hp).ne_zero
  have pos : 0<M := Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (nz p hp))
  have cop : Set.Pairwise (S:Set ℕ) (fun p q => (F p).Coprime (F q)) :=
    fun p hp q hq ne => Nat.coprime_pow_primes _ _ (prime p hp) (prime q hq) ne
  let crt := Nat.chineseRemainderOfFinset w F S nz cop
  refine ⟨crt.val+M,M,pos,?_⟩
  intro t p hp
  let n := crt.val+M+M*t
  change i p<n ∧ (n-i p).factorization p=e p ∧ p^(s p) ∣ n.centralBinom
  have pr := prime p hp
  have fd : F p ∣ M := dvd_prod_of_mem F hp
  have fM := Nat.le_of_dvd pos fd
  have nzr : n ≡ w p [MOD F p] := by
    have base : M ≡ 0 [MOD F p] := Nat.modEq_zero_iff_dvd.mpr fd
    have mul : M*t ≡ 0 [MOD F p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left fd t)
    simpa [n] using ((crt.property p hp).add base).add mul
  have ld : low p<p^(d p) := (Nat.lt_pow_succ_log_self pr.one_lt (low p)).trans_le
    (Nat.pow_le_pow_right pr.pos (le_max_right ..))
  have dr : d p≤r p := le_max_left ..
  have dp : p^(d p)≤F p := Nat.pow_le_pow_right pr.pos dr
  have small : i p<n := by
    have ll : i p≤low p := Nat.le_add_right ..
    exact ll.trans_lt (ld.trans_le (dp.trans (fM.trans (by
      dsimp only [n]; exact (Nat.le_add_left M crt.val).trans (Nat.le_add_right _ _)))))
  have ws : w p ≡ low p [MOD p^(d p)] := by
    have z : p^(d p)*u p ≡ 0 [MOD p^(d p)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have paired := (Nat.ModEq.refl (low p)).add z
    rw [Nat.add_zero] at paired
    exact paired
  have ex : e p+1≤d p := le_max_left ..
  have sameLow : low p ≡ n [MOD p^(e p+1)] :=
    ((nzr.of_dvd (pow_dvd_pow p dr)).trans ws).symm.of_dvd (pow_dvd_pow _ ex)
  refine ⟨small,exact_shift_from_residue pr small sameLow,?_⟩
  have seed : s p ≤ (w p).centralBinom.factorization p := high_block_supplies pr ld
  have bound : w p+w p < p^(r p+1) :=
    (Nat.lt_pow_succ_log_self pr.one_lt _).trans_le
      (Nat.pow_le_pow_right pr.pos ((le_max_right ..).trans (Nat.le_succ (r p))))
  exact (pr.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    (seed.trans (transport_small_carries p (r p) (w p) n pr nzr.symm bound))
end PrimePowerWindow

namespace PrimePowerWindow

/-- Every positive arithmetic progression has arbitrarily late terms at
which a new, arbitrarily large prime divides n-i but misses the central
binomial coefficient. Thus a fixed residue class can enforce any finite
set of local tests, yet cannot enforce the divisibility for all primes. -/
theorem progression_has_unpaid_primes (a M i L : ℕ) (hM : 0<M) :
    ∃ t p : ℕ, L<t ∧ L<p ∧ p.Prime ∧ i<a+M*t ∧
      p ∣ a+M*t-i ∧ ¬ p ∣ (a+M*t).centralBinom := by
  let c := a+M*(i+1)-i
  have first : i<a+M*(i+1) := by
    have large := Nat.mul_le_mul_right (i+1) hM
    simp only [Nat.one_mul] at large
    omega
  have cp : 0<c := Nat.sub_pos_of_lt first
  have eq : i+c=a+M*(i+1) := by dsimp [c]; omega
  obtain ⟨p,hp,hbig,cong⟩ := Nat.exists_prime_gt_modEq_one (2*c+2*i+a+M*L+L+2) hM.ne'
  have residue : M ∣ p-1 := cong.symm.dvd'
  obtain ⟨v,hv⟩ := residue
  have pform : p=1+M*v := by omega
  let t := i+1+c*v
  let n := a+M*t
  have nf : n=i+p*c := by
    dsimp only [n,t]
    calc
      a+M*(i+1+c*v) = (a+M*(i+1))+M*(c*v) := by ring
      _ = i+p*c := by rw [← eq,pform]; ring
  have pn : p≤n := by
    have le := Nat.mul_le_mul_left p cp
    simp only [Nat.mul_one] at le
    omega
  have late : L<t := by
    by_contra! h
    have le := Nat.mul_le_mul_left M h
    dsimp [n] at pn
    omega
  have ni : i<n := by have := Nat.mul_pos hp.pos cp; omega
  have delta : n-i=p*c := by omega
  have pd : p ∣ n-i := delta ▸ dvd_mul_right p c
  refine ⟨t,p,late,by omega,hp,ni,pd,?_⟩
  change ¬p ∣ n.centralBinom
  intro paid
  have bound := prime_power_obstruction n i p 1 hp (by omega) ni (by decide)
    (by simpa using pd) (by simpa using paid)
  rw [pow_one,delta,pow_two,show 2*(p*c)=p*(2*c) by ring] at bound
  have := Nat.le_of_mul_le_mul_left bound hp.pos
  omega

end PrimePowerWindow

namespace PrimePowerWindow

/-- Finite sets of prime tests can pass with every specified valuation
exact while a prime beyond any prescribed bound still defeats one row. -/
theorem finite_tests_admit_failures (S : Finset ℕ) (i e s : ℕ → ℕ)
    (prime : ∀ p ∈ S, p.Prime) (j L : ℕ) :
    ∃ n p : ℕ, L<n ∧ L<p ∧ p∉S ∧ p.Prime ∧ j<n ∧
      p ∣ n-j ∧ ¬p ∣ n.centralBinom ∧
      ∀ q ∈ S, i q<n ∧ (n-i q).factorization q=e q ∧ q^(s q) ∣ n.centralBinom := by
  obtain ⟨a,M,mp,all⟩ := prescribed_window_progression S i e s prime
  let B := max L (S.sup id)
  obtain ⟨t,p,bt,bp,pr,jt,div,fail⟩ := progression_has_unpaid_primes a M j B mp
  have lb : L≤B := le_max_left ..
  have sb : S.sup id≤B := le_max_right ..
  have tm := Nat.mul_le_mul_right t mp
  simp only [Nat.one_mul] at tm
  refine ⟨a+M*t,p,by omega,by omega,?_,pr,jt,div,fail,all t⟩
  intro mem
  have ps : p≤S.sup id := Finset.le_sup (f:=id) mem
  omega

end PrimePowerWindow
