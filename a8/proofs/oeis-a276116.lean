import OMAStatements.S_oeis_a276116

namespace Q1A276116

open ArithmeticFunction

/-- If a prime `l ≠ 2` divides a linear form at two points at distance at most 2,
it divides both coefficients. -/
theorem two {l A b x y : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hxy : x < y) (hy : y ≤ x + 2)
    (h1 : l ∣ A * x + b) (h2 : l ∣ A * y + b) : l ∣ A ∧ l ∣ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  have e : A * (x + d + 1) + b = (A * x + b) + A * (d + 1) := by ring
  rw [e] at h2
  have h3 : l ∣ A * (d + 1) := (Nat.dvd_add_right h1).1 h2
  have hA : l ∣ A := by
    rcases (hl.dvd_mul).1 h3 with h | h
    · exact h
    · exfalso
      have h4 := Nat.le_of_dvd (Nat.succ_pos d) h
      have h5 := hl.two_le
      omega
  exact ⟨hA, (Nat.dvd_add_right (Dvd.dvd.mul_right hA x)).1 h1⟩

/-- Local solvability of the pair of forms `A x + b`, `n x + c`. -/
theorem loc (A n b c l : ℕ) (hl : l.Prime) (h : n * b + 1 = A * c)
    (hpar : Even A ↔ ¬ Even n) : ∃ x, ¬ l ∣ (A * x + b) * (n * x + c) := by
  by_contra hcon
  push_neg at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  by_cases hl2 : l = 2
  · subst hl2
    have e1 : Even (n * b + 1) ↔ Even (A * c) := by rw [h]
    rw [← even_iff_two_dvd] at h0 h1
    simp only [mul_zero, zero_add, mul_one, Nat.even_mul, Nat.even_add,
      Nat.even_add_one] at h0 h1 e1
    tauto
  · have F : ¬ (l ∣ A ∧ l ∣ b) := by
      rintro ⟨hA, hb⟩
      have h3 : l ∣ n * b + 1 := by rw [h]; exact Dvd.dvd.mul_right hA c
      have h4 : l ∣ n * b := Dvd.dvd.mul_left hb n
      have h5 : l ∣ 1 := (Nat.dvd_add_right h4).1 h3
      exact hl.one_lt.ne' (Nat.dvd_one.1 h5)
    have G : ¬ (l ∣ n ∧ l ∣ c) := by
      rintro ⟨hn, hc⟩
      have h3 : l ∣ n * b + 1 := by rw [h]; exact Dvd.dvd.mul_left hc A
      have h4 : l ∣ n * b := Dvd.dvd.mul_right hn b
      have h5 : l ∣ 1 := (Nat.dvd_add_right h4).1 h3
      exact hl.one_lt.ne' (Nat.dvd_one.1 h5)
    have l01 : (0 : ℕ) < 1 := by norm_num
    have l02 : (0 : ℕ) < 2 := by norm_num
    have l12 : (1 : ℕ) < 2 := by norm_num
    have m01 : (1 : ℕ) ≤ 0 + 2 := by norm_num
    have m02 : (2 : ℕ) ≤ 0 + 2 := by norm_num
    have m12 : (2 : ℕ) ≤ 1 + 2 := by norm_num
    rcases (hl.dvd_mul).1 h0 with f0 | g0 <;>
    rcases (hl.dvd_mul).1 h1 with f1 | g1 <;>
    rcases (hl.dvd_mul).1 h2 with f2 | g2 <;>
    first
      | exact F (two hl hl2 l01 m01 f0 f1)
      | exact F (two hl hl2 l02 m02 f0 f2)
      | exact F (two hl hl2 l12 m12 f1 f2)
      | exact G (two hl hl2 l01 m01 g0 g1)
      | exact G (two hl hl2 l02 m02 g0 g2)
      | exact G (two hl hl2 l12 m12 g1 g2)

/-- A particular solution of `n b + 1 = A c`. -/
theorem bez (n A : ℕ) (hc : Nat.Coprime n A) (hA : 1 < A) : ∃ b c, n * b + 1 = A * c := by
  obtain ⟨m, hm⟩ := Nat.exists_mul_emod_eq_one_of_coprime hc hA
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  have hnm : n * m = (A' + 1) * (n * m / (A' + 1)) + 1 := by
    have h1 := Nat.div_add_mod (n * m) (A' + 1)
    rw [hm] at h1
    exact h1.symm
  refine ⟨A' * m, A' * (n * m / (A' + 1)) + 1, ?_⟩
  generalize n * m / (A' + 1) = t at hnm ⊢
  calc n * (A' * m) + 1 = A' * (n * m) + 1 := by ring
    _ = A' * ((A' + 1) * t + 1) + 1 := by rw [hnm]
    _ = (A' + 1) * (A' * t + 1) := by ring

theorem card_pos (n : ℕ) (hn : 1 ≤ n) (hn1 : n ≠ 1) : cardFactors n ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hp := Nat.minFac_prime hn1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    omega
  have e : cardFactors n = cardFactors (n.minFac * m) := congrArg _ hm
  rw [e, cardFactors_mul hp.ne_zero hm0, cardFactors_apply_prime hp]
  omega

end Q1A276116

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a276116.main := by
  intro hD n hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨2, by norm_num, ?_⟩
    show cardFactors 2 = cardFactors 3
    rw [cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]
  · obtain ⟨w, hwdef⟩ : ∃ w, w = cardFactors n := ⟨_, rfl⟩
    have hw0 : w ≠ 0 := by rw [hwdef]; exact Q1A276116.card_pos n hn hn1
    obtain ⟨r, hrdef⟩ : ∃ r, r = (n + 1).minFac := ⟨_, rfl⟩
    have hr : r.Prime := by
      rw [hrdef]; exact Nat.minFac_prime (by omega)
    have hrn : ¬ r ∣ n := by
      intro hdiv
      have h1 : r ∣ n + 1 := by rw [hrdef]; exact Nat.minFac_dvd (n + 1)
      have h2 : r ∣ 1 := (Nat.dvd_add_right hdiv).1 h1
      exact hr.one_lt.ne' (Nat.dvd_one.1 h2)
    have hA1 : 1 < r ^ w := by
      first
        | exact Nat.one_lt_pow hw0 hr.one_lt
        | exact one_lt_pow₀ hr.one_lt hw0
    have hcop : Nat.Coprime n (r ^ w) :=
      Nat.Coprime.pow_right w ((Nat.Prime.coprime_iff_not_dvd hr).2 hrn).symm
    obtain ⟨b, c, h⟩ := Q1A276116.bez n (r ^ w) hcop hA1
    have hpar : Even (r ^ w) ↔ ¬ Even n := by
      rw [Nat.even_pow, hr.even_iff, hrdef, Nat.minFac_eq_two_iff, ← even_iff_two_dvd,
        Nat.even_add_one]
      exact ⟨fun h => h.1, fun h => ⟨h, hw0⟩⟩
    have ha : ∀ i : Fin 2, 0 < (![r ^ w, n] : Fin 2 → ℕ) i := by
      intro i
      fin_cases i
      · show 0 < r ^ w
        exact Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero)
      · show 0 < n
        omega
    have hloc : ∀ p : ℕ, p.Prime → ∃ x : ℕ,
        ¬ p ∣ ∏ i, ((![r ^ w, n] : Fin 2 → ℕ) i * x + (![b, c] : Fin 2 → ℕ) i) := by
      intro p hp
      obtain ⟨x, hx⟩ := Q1A276116.loc (r ^ w) n b c p hp h hpar
      refine ⟨x, ?_⟩
      rw [Fin.prod_univ_two]
      first
        | exact hx
        | simpa using hx
    obtain ⟨x, hx⟩ := (hD 2 ![r ^ w, n] ![b, c] ha hloc).nonempty
    have hp' : (r ^ w * x + b).Prime := hx 0
    have hq' : (n * x + c).Prime := hx 1
    refine ⟨r ^ w * x + b, hp'.pos, ?_⟩
    have key : (r ^ w * x + b) * n + 1 = r ^ w * (n * x + c) := by
      calc (r ^ w * x + b) * n + 1 = r ^ w * x * n + (n * b + 1) := by ring
        _ = r ^ w * x * n + r ^ w * c := by rw [h]
        _ = r ^ w * (n * x + c) := by ring
    rw [key, cardFactors_mul hp'.ne_zero (by omega : n ≠ 0),
      cardFactors_mul (pow_ne_zero _ hr.ne_zero) hq'.ne_zero,
      cardFactors_apply_prime hp', cardFactors_apply_prime hq',
      cardFactors_apply_prime_pow hr, ← hwdef]
    omega
