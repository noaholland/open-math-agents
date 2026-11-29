import OMAReductions.R_mse_2730611_R1

-- Step mse-2730611.R1.H1: hypothesis H1 of reduction mse-2730611.R1
-- Credit: @noaholland
/-!
`F_p` is monic of degree `p - 1`. Reduce modulo `p`: the sum over `k < p` becomes the sum over
all of `ZMod p`, where `∑ x, x ^ j` vanishes for `j < p - 1` and `∑ x, x ^ (p - 1) = -1`. Only the
leading coefficient survives, so the sum is `-1`. The power-sum argument follows the proof of
mse-2615963.R1.H1 by @luciusacarr.
-/

namespace FibPolyPrime

open Polynomial Finset OMA.S_mse_2730611

theorem fib_zero : fibPoly 0 = 0 := by
  first | rw [fibPoly] | simp [fibPoly] | rfl

theorem fib_one : fibPoly 1 = 1 := by
  first | rw [fibPoly] | simp [fibPoly] | rfl

theorem fib_rec (n : ℕ) : fibPoly (n + 2) = X * fibPoly (n + 1) + fibPoly n := by
  first | rw [fibPoly] | simp [fibPoly] | rfl

theorem fib_two : fibPoly 2 = X := by
  simpa [fib_one, fib_zero] using fib_rec 0

theorem deg (n : ℕ) :
    (fibPoly (n + 1)).natDegree ≤ n ∧ (fibPoly (n + 2)).natDegree ≤ n + 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show (fibPoly 1).natDegree ≤ 0
      rw [fib_one]; simp
    · show (fibPoly 2).natDegree ≤ 1
      rw [fib_two]; simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [fib_rec (n + 1)]
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih.1.trans (by omega)))
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_X_le (R := ℤ)
    have h2 : (fibPoly (n + 1 + 1)).natDegree ≤ n + 1 := ih.2
    omega

theorem lead (n : ℕ) :
    (fibPoly (n + 1)).coeff n = 1 ∧ (fibPoly (n + 2)).coeff (n + 1) = 1 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show (fibPoly 1).coeff 0 = 1
      rw [fib_one]; simp
    · show (fibPoly 2).coeff 1 = 1
      rw [fib_two]; simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h2 : (fibPoly (n + 1 + 1)).coeff (n + 1) = 1 := ih.2
    rw [fib_rec (n + 1), coeff_add, coeff_X_mul, h2,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg n).1 (by omega)), add_zero]

theorem sum_pow_card_sub_one (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ x : ZMod p, x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega)]
      simp
    · rw [ZMod.pow_card_sub_one_eq_one hx]
      simp [hx]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, CharP.cast_eq_zero, mul_one]
  ring

end FibPolyPrime

open Polynomial Finset OMA.S_mse_2730611 FibPolyPrime in
theorem OMA.solution : OMA.R_mse_2730611_R1.H1 := by
  intro p hp
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  set F := ZMod (m + 1)
  push_cast
  have hmap : ∀ k : ℕ, (((fibPoly (m + 1)).eval (k : ℤ) : ℤ) : F) =
      ((fibPoly (m + 1)).map (Int.castRingHom F)).eval (k : F) := by
    intro k
    have := eval_intCast_map (Int.castRingHom F) (fibPoly (m + 1)) (k : ℤ)
    simpa using this.symm
  rw [Finset.sum_congr rfl (fun k _ => hmap k)]
  have hsum : ∑ k ∈ range (m + 1), ((fibPoly (m + 1)).map (Int.castRingHom F)).eval (k : F) =
      ∑ x : F, ((fibPoly (m + 1)).map (Int.castRingHom F)).eval x := by
    refine Finset.sum_bij' (fun k _ => (k : F)) (fun x _ => x.val) (by simp)
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
    · intro x _
      exact ZMod.natCast_zmod_val x
  rw [hsum]
  have hdeg : ((fibPoly (m + 1)).map (Int.castRingHom F)).natDegree < m + 1 := by
    have h1 := natDegree_map_le (f := Int.castRingHom F) (p := fibPoly (m + 1))
    have h2 := (deg m).1
    omega
  simp_rw [eval_eq_sum_range' hdeg]
  rw [Finset.sum_comm, Finset.sum_range_succ]
  have hlow : ∀ j ∈ range m,
      ∑ x : F, ((fibPoly (m + 1)).map (Int.castRingHom F)).coeff j * x ^ j = 0 := by
    intro j hj
    rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
    rw [ZMod.card]
    have := Finset.mem_range.1 hj
    omega
  rw [Finset.sum_eq_zero hlow, zero_add, ← Finset.mul_sum]
  have hc : ((fibPoly (m + 1)).map (Int.castRingHom F)).coeff m = 1 := by
    rw [coeff_map, (lead m).1]
    simp
  rw [hc, one_mul]
  have := sum_pow_card_sub_one (m + 1)
  simpa using this
