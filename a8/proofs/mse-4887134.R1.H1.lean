import OMAReductions.R_mse_4887134_R1

-- Step mse-4887134.R1.H1: hypothesis H1 of reduction mse-4887134.R1
-- Credit: @noaholland
-- Fermat's little theorem: 2 is coprime to the odd prime N = 3 * 2 ^ k + 1 and φ(N) = N - 1.

theorem OMA.solution : OMA.R_mse_4887134_R1.H1 := by
  intro k _ hp
  have hcop : Nat.Coprime 2 (3 * 2 ^ k + 1) :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp, Nat.add_sub_cancel] at h
  exact h
