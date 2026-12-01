import OMAReductions.R_BealConjecture_beal_conjecture_R1
import Mathlib.NumberTheory.FLT.Three

/-!
# Odd-prime signatures of Beal: peel off the cases settled in the literature

Reduction BealConjecture.beal_conjecture.R1.H1.R2 of step BealConjecture.beal_conjecture.R1.H1
(Beal for exponents that are all odd primes).
Credit: @noaholland

The signature (3,3,3) is Euler's case of Fermat, proved in Mathlib (fermatLastTheoremThree) and
used directly in main, so it is no hypothesis. What is left is split by signature:

* H1: (p,p,p), p >= 5. Fermat's Last Theorem (Wiles, Taylor-Wiles 1995). Known, not in Mathlib.
* H2: (p,p,3), p >= 5, over the integers so that it covers every position of the cube.
  Darmon-Merel 1997, Winding quotients and some variants of Fermat's Last Theorem
  (unconditional since modularity of all elliptic curves over Q, Breuil-Conrad-Diamond-Taylor 2001).
  Known, not in Mathlib.
* H3: (3,3,p), p >= 5, over the integers. Known for every prime p up to 10^9 (Bruin, Dahmen,
  Kraus, Chen-Siksek) and for p = 2 mod 3 (Freitas 2016). Open in general.
* H4: every other odd-prime signature (all exponents distinct, or two equal exponents p >= 5
  with a third prime q >= 5, q different from p). Open.

H2, H3 and H4 are each implied by Beal, and H1 by Fermat, so nothing stronger than the target is
assumed. The difficulty that remains is entirely in H3 and H4.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2

/-- Fermat's Last Theorem for prime exponents at least five (Wiles). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p

/-- Signature (p,p,3) over the integers (Darmon-Merel): a nonzero solution is not primitive. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ p + b ^ p = c ^ 3 → ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b ∧ (q : ℤ) ∣ c

/-- Signature (3,3,p) over the integers: a nonzero solution is not primitive. -/
def H3 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ 3 + b ^ 3 = c ^ p → ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b ∧ (q : ℤ) ∣ c

/-- All remaining odd-prime signatures: not (p,p,p), not a permutation of (p,p,3) or (3,3,p). -/
def H4 : Prop :=
  ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    ¬ (x = y ∧ (z = x ∨ z = 3 ∨ x = 3)) → ¬ (x = z ∧ (y = 3 ∨ x = 3)) →
    ¬ (y = z ∧ (x = 3 ∨ y = 3)) →
    A ^ x + B ^ y = C ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

lemma five_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra h
  have h4 : p = 4 := by omega
  rw [h4] at hp
  exact absurd hp (by norm_num)

lemma neg_pow_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (a : ℤ) : (-a) ^ p = -(a ^ p) :=
  Odd.neg_pow (hp.odd_of_ne_two (by omega)) a

lemma lift_nat {q A B C : ℕ} (hq : q.Prime) (ha : (q : ℤ) ∣ (A : ℤ)) (hb : (q : ℤ) ∣ (B : ℤ))
    (hc : (q : ℤ) ∣ (C : ℤ)) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C :=
  ⟨q, hq, Int.natCast_dvd_natCast.mp ha, Int.natCast_dvd_natCast.mp hb,
    Int.natCast_dvd_natCast.mp hc⟩

/-- A ^ p + B ^ p = C ^ 3. -/
lemma sig_pp3 (h2 : H2) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ p + B ^ p = C ^ 3) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases h3 : p = 3
  · rw [h3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ p + (B : ℤ) ^ p = (C : ℤ) ^ 3 := by exact_mod_cast heq
    obtain ⟨q, hq, ha, hb, hc⟩ := h2 p (A : ℤ) (B : ℤ) (C : ℤ) hp (five_le_of_prime hp hp2 h3)
      (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB) (Nat.cast_ne_zero.mpr hC) hZ
    exact lift_nat hq ha hb hc

/-- A ^ p + B ^ 3 = C ^ p, read as C ^ p + (-A) ^ p = B ^ 3. -/
lemma sig_p3p (h2 : H2) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ p + B ^ 3 = C ^ p) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases h3 : p = 3
  · rw [h3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ p + (B : ℤ) ^ 3 = (C : ℤ) ^ p := by exact_mod_cast heq
    have hZ' : (C : ℤ) ^ p + (-(A : ℤ)) ^ p = (B : ℤ) ^ 3 := by
      rw [neg_pow_prime hp hp2]
      linear_combination (-1 : ℤ) * hZ
    obtain ⟨q, hq, hc, ha, hb⟩ := h2 p (C : ℤ) (-(A : ℤ)) (B : ℤ) hp
      (five_le_of_prime hp hp2 h3) (Nat.cast_ne_zero.mpr hC)
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hA)) (Nat.cast_ne_zero.mpr hB) hZ'
    exact lift_nat hq ((dvd_neg).mp ha) hb hc

/-- A ^ 3 + B ^ 3 = C ^ p. -/
lemma sig_33p (h3 : H3) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ 3 + B ^ 3 = C ^ p) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases hp3 : p = 3
  · rw [hp3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ 3 + (B : ℤ) ^ 3 = (C : ℤ) ^ p := by exact_mod_cast heq
    obtain ⟨q, hq, ha, hb, hc⟩ := h3 p (A : ℤ) (B : ℤ) (C : ℤ) hp (five_le_of_prime hp hp2 hp3)
      (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB) (Nat.cast_ne_zero.mpr hC) hZ
    exact lift_nat hq ha hb hc

/-- A ^ 3 + B ^ p = C ^ 3, read as C ^ 3 + (-A) ^ 3 = B ^ p. -/
lemma sig_3p3 (h3 : H3) {A B C p : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hp : p.Prime)
    (hp2 : 2 < p) (heq : A ^ 3 + B ^ p = C ^ 3) : ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  by_cases hp3 : p = 3
  · rw [hp3] at heq
    exact (fermatLastTheoremThree A B C hA hB hC heq).elim
  · have hZ : (A : ℤ) ^ 3 + (B : ℤ) ^ p = (C : ℤ) ^ 3 := by exact_mod_cast heq
    have hZ' : (C : ℤ) ^ 3 + (-(A : ℤ)) ^ 3 = (B : ℤ) ^ p := by
      linear_combination (-1 : ℤ) * hZ
    obtain ⟨q, hq, hc, ha, hb⟩ := h3 p (C : ℤ) (-(A : ℤ)) (B : ℤ) hp
      (five_le_of_prime hp hp2 hp3) (Nat.cast_ne_zero.mpr hC)
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hA)) (Nat.cast_ne_zero.mpr hB) hZ'
    exact lift_nat hq ((dvd_neg).mp ha) hb hc

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1.H1 := by
  intro h1 h2 h3 h4 A B C x y z hA hB hC hx hy hz heq
  by_cases c1 : x = y ∧ (z = x ∨ z = 3 ∨ x = 3)
  · obtain ⟨hxy, hc⟩ := c1
    rw [← hxy] at heq
    rcases hc with hzx | hz3 | hx3
    · rw [hzx] at heq
      exfalso
      by_cases hx3 : x = 3
      · rw [hx3] at heq
        exact fermatLastTheoremThree A B C hA hB hC heq
      · exact h1 x hx.2 (five_le_of_prime hx.2 hx.1 hx3) A B C hA hB hC heq
    · rw [hz3] at heq
      exact sig_pp3 h2 hA hB hC hx.2 hx.1 heq
    · rw [hx3] at heq
      exact sig_33p h3 hA hB hC hz.2 hz.1 heq
  by_cases c2 : x = z ∧ (y = 3 ∨ x = 3)
  · obtain ⟨hxz, hc⟩ := c2
    rw [← hxz] at heq
    rcases hc with hy3 | hx3
    · rw [hy3] at heq
      exact sig_p3p h2 hA hB hC hx.2 hx.1 heq
    · rw [hx3] at heq
      exact sig_3p3 h3 hA hB hC hy.2 hy.1 heq
  by_cases c3 : y = z ∧ (x = 3 ∨ y = 3)
  · obtain ⟨hyz, hc⟩ := c3
    rw [← hyz, Nat.add_comm] at heq
    rcases hc with hx3 | hy3
    · rw [hx3] at heq
      obtain ⟨r, hr, hb, ha, hc'⟩ := sig_p3p h2 hB hA hC hy.2 hy.1 heq
      exact ⟨r, hr, ha, hb, hc'⟩
    · rw [hy3] at heq
      obtain ⟨r, hr, hb, ha, hc'⟩ := sig_3p3 h3 hB hA hC hx.2 hx.1 heq
      exact ⟨r, hr, ha, hb, hc'⟩
  exact h4 hA hB hC hx hy hz c1 c2 c3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2
