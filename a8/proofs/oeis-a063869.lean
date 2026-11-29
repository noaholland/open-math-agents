import OMAStatements.S_oeis_a063869

/-!
sigma(x) = 3^n forces x = 1 or x = 2, so n <= 1.  Unconditional and elementary.

For a prime power p^e (e >= 1) dividing x exactly, sigma(p^e) = 1 + p + ... + p^e divides 3^n,
so it is a power of 3.
* p = 2: 2^(e+1) - 1 = 3^a, and 3^a mod 8 is 1 or 3, so e = 1.
* p odd: the number of terms e+1 is odd (parity), p = 1 mod 3 (else the sum is 1 mod 3), hence
  3 | e+1 = 3m, and with Q = p^m the factor 1 + Q + Q^2 > 3 divides 3^a, but 1 + Q + Q^2 is
  never divisible by 9.
-/

open OMA.S_oeis_a063869

namespace OMAa063869Aux

open Finset

theorem F1 (q n : ℕ) : q * (∑ k ∈ range n, (q + 1) ^ k) + 1 = (q + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ, ← ih]
    ring

theorem F1' (p n : ℕ) (hp : 1 ≤ p) : (p - 1) * (∑ k ∈ range n, p ^ k) + 1 = p ^ n := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have := F1 q n
  rw [Nat.add_sub_cancel]
  exact this

theorem G3 (q m : ℕ) (hq : 0 < q) :
    ∑ k ∈ range (3 * m), (q + 1) ^ k
      = (∑ k ∈ range m, (q + 1) ^ k) * (1 + (q + 1) ^ m + (q + 1) ^ m * (q + 1) ^ m) := by
  have key : ∀ A B P : ℕ, q * A + 1 = P ^ 3 → q * B + 1 = P → A = B * (1 + P + P * P) := by
    intro A B P h1 h2
    subst h2
    apply Nat.eq_of_mul_eq_mul_left hq
    have : q * A + 1 = q * (B * (1 + (q * B + 1) + (q * B + 1) * (q * B + 1))) + 1 := by
      rw [h1]; ring
    exact Nat.add_right_cancel this
  exact key _ _ _ (by rw [← pow_mul']; exact F1 q (3 * m)) (F1 q m)

theorem T9 (Q : ℕ) (h : (1 + Q + Q * Q) % 9 = 0) : False := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 9 ∧ Q = 9 * k + r :=
    ⟨Q / 9, Q % 9, Nat.mod_lt _ (by norm_num), by omega⟩
  have key : 1 + (9 * k + r) + (9 * k + r) * (9 * k + r)
      = 9 * (k + 9 * k * k + 2 * k * r) + (1 + r + r * r) := by ring
  rw [key] at h
  generalize (k + 9 * k * k + 2 * k * r) = X at h
  interval_cases r <;> omega

theorem M2 (p n : ℕ) (hp : p % 2 = 1) : (∑ k ∈ range n, p ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : p ^ n % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
    rw [sum_range_succ]; omega

theorem M3 (p n : ℕ) (hp : p % 3 = 1) : (∑ k ∈ range n, p ^ k) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : p ^ n % 3 = 1 := by rw [Nat.pow_mod, hp]; simp
    rw [sum_range_succ]; omega

theorem mm11 (x y : ℕ) (hx : x % 3 = 1) (hy : y % 3 = 1) : (x * y) % 3 = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 3 * u + 1 := ⟨x / 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = 3 * t + 1 := ⟨y / 3, by omega⟩
  have : (3 * u + 1) * (3 * t + 1) = 3 * (3 * u * t + u + t) + 1 := by ring
  rw [this]; omega

theorem mm12 (x y : ℕ) (hx : x % 3 = 1) (hy : y % 3 = 2) : (x * y) % 3 = 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 3 * u + 1 := ⟨x / 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = 3 * t + 2 := ⟨y / 3, by omega⟩
  have : (3 * u + 1) * (3 * t + 2) = 3 * (3 * u * t + 2 * u + t) + 2 := by ring
  rw [this]; omega

theorem mm22 (x y : ℕ) (hx : x % 3 = 2) (hy : y % 3 = 2) : (x * y) % 3 = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 3 * u + 2 := ⟨x / 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = 3 * t + 2 := ⟨y / 3, by omega⟩
  have : (3 * u + 2) * (3 * t + 2) = 3 * (3 * u * t + 2 * u + 2 * t + 1) + 1 := by ring
  rw [this]; omega

theorem oddpow (p j : ℕ) (hp : p % 3 = 2) : p ^ (2 * j + 1) % 3 = 2 := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    have e : p ^ (2 * (j + 1) + 1) = (p * p) * p ^ (2 * j + 1) := by ring
    rw [e]
    exact mm12 _ _ (mm22 p p hp hp) ih

theorem pow3mod8 (a : ℕ) : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem K2 (e a : ℕ) (he : 1 ≤ e) (h : ∑ k ∈ range (e + 1), 2 ^ k = 3 ^ a) : e = 1 := by
  have f := F1' 2 (e + 1) (by norm_num)
  rw [h] at f
  by_contra hne
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  have e8 : 2 ^ (c + 2 + 1) = 8 * 2 ^ c := by ring
  have := pow3mod8 a
  omega

theorem Kodd (p e a : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (he : 1 ≤ e)
    (h : ∑ k ∈ range (e + 1), p ^ k = 3 ^ a) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have h' := h
  rw [sum_range_succ, sum_range_succ] at h'
  have hpd : 0 < p ^ d := pow_pos (by omega) d
  have hpd1 : 0 < p ^ (d + 1) := pow_pos (by omega) (d + 1)
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := by
    rcases a with _ | c
    · exfalso; rw [pow_zero] at h'; omega
    · exact ⟨c, rfl⟩
  have e3 : 3 ^ (c + 1) = 3 ^ c * 3 := pow_succ 3 c
  have hodd3 : 3 ^ (c + 1) % 2 = 1 := by
    have := M2 3 (c + 1) (by norm_num)
    have f := F1' 3 (c + 1) (by norm_num)
    omega
  have hpar := M2 p (d + 1 + 1) hodd
  rw [h] at hpar
  have f := F1' p (d + 1 + 1) (by omega)
  rw [h] at f
  have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · -- p = 3
    have hp3' : 3 = p := by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · exact h
    subst hp3'
    have e1 : 3 ^ (d + 1 + 1) = 3 ^ (d + 1) * 3 := pow_succ 3 (d + 1)
    omega
  · -- p ≡ 1 mod 3
    have hm3 := M3 p (d + 1 + 1) h1
    rw [h] at hm3
    obtain ⟨m, hm⟩ : ∃ m, d + 1 + 1 = 3 * m := ⟨(d + 1 + 1) / 3, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hm, G3 q m (by omega)] at h
    have hdvd : (1 + (q + 1) ^ m + (q + 1) ^ m * (q + 1) ^ m) ∣ 3 ^ (c + 1) := Dvd.intro_left _ h
    obtain ⟨b, hb, hT⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdvd
    have hQ : q + 1 ≤ (q + 1) ^ m := Nat.le_self_pow (by omega) _
    generalize (q + 1) ^ m = Q at hT hQ
    have hQQ : 3 * 3 ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    by_cases hb2 : b ≤ 1
    · have h31 : 3 ^ b ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hb2
      rw [pow_one] at h31
      omega
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      have e9 : 3 ^ (b' + 2) = 9 * 3 ^ b' := by ring
      apply T9 Q
      omega
  · -- p ≡ 2 mod 3
    obtain ⟨j, hj⟩ : ∃ j, d + 1 + 1 = 2 * j + 1 := ⟨(d + 1) / 2, by omega⟩
    have hpn := oddpow p j h2
    rw [← hj] at hpn
    obtain ⟨t, ht⟩ : ∃ t, p = 3 * t + 2 := ⟨p / 3, by omega⟩
    have hsub : p - 1 = 3 * t + 1 := by omega
    rw [hsub, e3] at f
    have e5 : (3 * t + 1) * (3 ^ c * 3) = 3 * ((3 * t + 1) * 3 ^ c) := by ring
    rw [e5] at f
    omega

theorem K (p e a : ℕ) (hp : p.Prime) (he : 1 ≤ e) (h : ∑ k ∈ range (e + 1), p ^ k = 3 ^ a) :
    p = 2 ∧ e = 1 := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · subst h2
    exact ⟨rfl, K2 e a he h⟩
  · exact (Kodd p e a hp hodd he h).elim

theorem P (x n p : ℕ) (hx : x ≠ 0) (hp : p.Prime) (hpx : p ∣ x)
    (h : ArithmeticFunction.sigma 1 x = 3 ^ n) : p = 2 ∧ ¬ 4 ∣ x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hpx
    exact hm hpx
  have hcop : Nat.Coprime (p ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro _ h)
  obtain ⟨h2, h1⟩ := K p e a hp (by omega) ha
  subst h2
  subst h1
  refine ⟨rfl, ?_⟩
  rw [pow_one]
  omega

theorem sigma2 : ArithmeticFunction.sigma 1 2 = 3 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
  rw [pow_one] at this
  rw [this]
  decide

end OMAa063869Aux

open OMAa063869Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a063869.main := by
  rintro ⟨x, n, hn, h⟩
  have h9 : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpos : 0 < 3 ^ n := pow_pos (by norm_num) n
  have hx : x ≠ 0 := by
    rintro rfl
    first
      | (rw [ArithmeticFunction.map_zero] at h; omega)
      | (simp at h; done)
      | (simp at h; omega)
  have key : ∀ p : ℕ, p.Prime → p ∣ x → p = 2 ∧ ¬ 4 ∣ x :=
    fun p hp hpx => P x n p hx hp hpx h
  obtain ⟨e, m, hm, hxe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx 2 (by norm_num)
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x := by rw [hxe]; exact Dvd.dvd.mul_left hpm _
    have := (key p hp hpx).1
    subst this
    exact hm hpm
  subst hm1
  rw [mul_one] at hxe
  have he : e ≤ 1 := by
    by_contra hc
    have h4 : (2 : ℕ) ^ 2 ∣ 2 ^ e := pow_dvd_pow 2 (by omega)
    have h2x : 2 ∣ x := by rw [hxe]; exact dvd_pow_self 2 (by omega)
    apply (key 2 Nat.prime_two h2x).2
    rw [hxe]
    exact h4
  have he01 : e = 0 ∨ e = 1 := by omega
  rcases he01 with rfl | rfl
  · rw [pow_zero] at hxe
    subst hxe
    have h1 : ArithmeticFunction.sigma 1 1 = 1 := by simp
    omega
  · rw [pow_one] at hxe
    subst hxe
    have := sigma2
    omega
