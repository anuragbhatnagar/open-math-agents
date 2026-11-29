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
