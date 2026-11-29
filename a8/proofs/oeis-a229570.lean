import OMAStatements.S_oeis_a229570

namespace A229570Aux

/-- Trial division by odd `d`, with fuel. -/
def noDiv : Nat → Nat → Nat → Bool
  | 0, d, n => decide (n < d * d)
  | f + 1, d, n =>
    if n < d * d then true else if n % d = 0 then false else noDiv f (d + 2) n

/-- Bool primality test. -/
def pb (n : Nat) : Bool :=
  if n < 2 then false else if n = 2 then true else if n % 2 = 0 then false else noDiv n 3 n

theorem prime_of_small (n d : Nat) (h2 : 2 ≤ n) (hlt : n < d * d)
    (H : ∀ m, 2 ≤ m → m < d → ¬ m ∣ n) : Nat.Prime n := by
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hp : Nat.Prime (Nat.minFac n) := Nat.minFac_prime hn1
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hdv : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have h2' : 2 ≤ Nat.minFac n := hp.two_le
  have hlt' : Nat.minFac n < d := by
    by_contra hge
    have hge' : d ≤ Nat.minFac n := Nat.le_of_not_lt hge
    have hmul : d * d ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul hge' hge'
    have hpow : Nat.minFac n ^ 2 = Nat.minFac n * Nat.minFac n := by ring
    omega
  exact H _ h2' hlt' hdv

theorem noDiv_sound (n : Nat) (h2 : 2 ≤ n) (hodd : n % 2 = 1) :
    ∀ f d, 3 ≤ d → d % 2 = 1 → (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) →
      noDiv f d n = true → Nat.Prime n := by
  intro f
  induction f with
  | zero =>
    intro d _ _ H h
    have h' : decide (n < d * d) = true := h
    exact prime_of_small n d h2 (of_decide_eq_true h') H
  | succ f ih =>
    intro d hd3 hdo H h
    have h' : (if n < d * d then true else if n % d = 0 then false else noDiv f (d + 2) n)
        = true := h
    by_cases h1 : n < d * d
    · exact prime_of_small n d h2 h1 H
    · rw [if_neg h1] at h'
      by_cases h3 : n % d = 0
      · rw [if_pos h3] at h'
        exact Bool.noConfusion h'
      · rw [if_neg h3] at h'
        refine ih (d + 2) (by omega) (by omega) ?_ h'
        intro m hm2 hmlt hmd
        have hcases : m < d ∨ m = d ∨ m = d + 1 := by omega
        rcases hcases with hc | hc | hc
        · exact H m hm2 hc hmd
        · rw [hc] at hmd
          exact h3 (Nat.mod_eq_zero_of_dvd hmd)
        · have h2m : 2 ∣ m := ⟨(d + 1) / 2, by omega⟩
          have h2n : 2 ∣ n := Nat.dvd_trans h2m hmd
          have := Nat.mod_eq_zero_of_dvd h2n
          omega

theorem noDiv_complete (n : Nat) (hp : Nat.Prime n) :
    ∀ f d, 3 ≤ d → n < d + f → noDiv f d n = true := by
  intro f
  induction f with
  | zero =>
    intro d hd3 hlt
    show decide (n < d * d) = true
    apply decide_eq_true
    have : d * 1 ≤ d * d := Nat.mul_le_mul (Nat.le_refl d) (by omega)
    omega
  | succ f ih =>
    intro d hd3 hlt
    show (if n < d * d then true else if n % d = 0 then false else noDiv f (d + 2) n) = true
    by_cases h1 : n < d * d
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h3 : n % d = 0
      · exfalso
        have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero h3
        have hor := (Nat.dvd_prime hp).1 hdv
        rcases hor with hor | hor
        · omega
        · rw [hor] at h1
          have : n * 3 ≤ n * n := Nat.mul_le_mul (Nat.le_refl n) (by omega)
          omega
      · rw [if_neg h3]
        exact ih (d + 2) (by omega) (by omega)

theorem pb_sound (n : Nat) (h : pb n = true) : Nat.Prime n := by
  have h' : (if n < 2 then false else if n = 2 then true else if n % 2 = 0 then false
      else noDiv n 3 n) = true := h
  by_cases h1 : n < 2
  · rw [if_pos h1] at h'
    exact Bool.noConfusion h'
  · rw [if_neg h1] at h'
    by_cases h2 : n = 2
    · rw [h2]
      exact Nat.prime_two
    · rw [if_neg h2] at h'
      by_cases h3 : n % 2 = 0
      · rw [if_pos h3] at h'
        exact Bool.noConfusion h'
      · rw [if_neg h3] at h'
        refine noDiv_sound n (by omega) (by omega) n 3 (Nat.le_refl 3) (by omega) ?_ h'
        intro m hm2 hmlt hmd
        have hm : m = 2 := by omega
        rw [hm] at hmd
        exact h3 (Nat.mod_eq_zero_of_dvd hmd)

theorem pb_complete (n : Nat) (hp : Nat.Prime n) : pb n = true := by
  show (if n < 2 then false else if n = 2 then true else if n % 2 = 0 then false
      else noDiv n 3 n) = true
  have h2 : 2 ≤ n := hp.two_le
  rw [if_neg (by omega)]
  by_cases h2' : n = 2
  · rw [if_pos h2']
  · rw [if_neg h2']
    by_cases h3 : n % 2 = 0
    · exfalso
      have hdv : 2 ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hor := (Nat.dvd_prime hp).1 hdv
      omega
    · rw [if_neg h3]
      exact noDiv_complete n hp n 3 (Nat.le_refl 3) (by omega)

/-- Binary modular exponentiation with fuel. -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powMod m f (b * b % m) (e / 2)
    else (b * powMod m f (b * b % m) (e / 2)) % m

theorem powMod_spec (m : Nat) : ∀ f b e, e < 2 ^ f → powMod m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e h
    have he : e = 0 := by
      have h1 : e < 1 := by simpa using h
      omega
    rw [he, pow_zero]
    rfl
  | succ f ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    have key : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
      (Nat.pow_mod (b * b) (e / 2) m).symm
    have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      rw [pow_mul, pow_two]
    show (if e = 0 then 1 % m
      else if e % 2 = 0 then powMod m f (b * b % m) (e / 2)
      else (b * powMod m f (b * b % m) (e / 2)) % m) = b ^ e % m
    by_cases he : e = 0
    · rw [if_pos he, he, pow_zero]
    · rw [if_neg he]
      by_cases hev : e % 2 = 0
      · rw [if_pos hev, ih _ _ h2, key, hsq]
        have h3 : 2 * (e / 2) = e := by omega
        rw [h3]
      · rw [if_neg hev, ih _ _ h2, key, hsq]
        have h3 : e = 2 * (e / 2) + 1 := by omega
        have e1 : b ^ e = b * b ^ (2 * (e / 2)) := by
          calc b ^ e = b ^ (2 * (e / 2) + 1) := by rw [← h3]
            _ = b * b ^ (2 * (e / 2)) := by rw [pow_succ, Nat.mul_comm]
        rw [e1]
        first
          | exact Nat.mul_mod_mod _ _ _
          | simp [Nat.mul_mod]

theorem fermat2 (n : Nat) (hp : Nat.Prime n) (h2 : n ≠ 2) : 2 ^ (n - 1) % n = 1 := by
  have hc : Nat.Coprime 2 n := (Nat.coprime_primes Nat.prime_two hp).2 (fun h => h2 h.symm)
  have h := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h
  have h' : 2 ^ (n - 1) % n = 1 % n := h
  rw [h', Nat.mod_eq_of_lt hp.one_lt]

/-- Necessary condition for primality (base 2 Fermat test below 2^32). -/
def may (n : Nat) : Bool :=
  if 4294967296 ≤ n then true else if n = 2 then true else if n % 2 = 0 then false
  else decide (powMod n 32 2 (n - 1) = 1)

theorem may_of_prime (n : Nat) (hp : Nat.Prime n) : may n = true := by
  show (if 4294967296 ≤ n then true else if n = 2 then true else if n % 2 = 0 then false
    else decide (powMod n 32 2 (n - 1) = 1)) = true
  by_cases h1 : 4294967296 ≤ n
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : n = 2
    · rw [if_pos h2]
    · rw [if_neg h2]
      by_cases h3 : n % 2 = 0
      · exfalso
        have hdv : 2 ∣ n := Nat.dvd_of_mod_eq_zero h3
        have hor := (Nat.dvd_prime hp).1 hdv
        omega
      · rw [if_neg h3]
        apply decide_eq_true
        have hlt : n - 1 < 2 ^ 32 := by
          have : (2 : Nat) ^ 32 = 4294967296 := by norm_num
          omega
        rw [powMod_spec n 32 2 (n - 1) hlt]
        exact fermat2 n hp h2

/-- Count of indices below `k` whose consecutive prime pair passes the test `t`. -/
noncomputable def G (t : Nat → Nat → Bool) (k : Nat) : Nat :=
  ((Finset.range k).filter fun i =>
    t (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1)) = true).card

theorem G_zero (t : Nat → Nat → Bool) : G t 0 = 0 := by
  unfold G
  simp

theorem G_succ (t : Nat → Nat → Bool) (k : Nat) :
    G t (k + 1) = G t k +
      (if t (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) = true then 1 else 0) := by
  unfold G
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- Walk over the naturals, testing each pair of consecutive primes. -/
def walk (t : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, n, prev, acc =>
    if pb n = true then
      (if prev = 0 then walk t f (n + 1) n acc
       else if t prev n = true then walk t f (n + 1) n (acc + 1)
       else walk t f (n + 1) n acc)
    else walk t f (n + 1) prev acc

def Inv (t : Nat → Nat → Bool) (n prev acc : Nat) : Prop :=
  (Nat.count Nat.Prime n = 0 ∧ prev = 0 ∧ acc = 0) ∨
    ∃ k, Nat.count Nat.Prime n = k + 1 ∧ prev = Nat.nth Nat.Prime k ∧ acc = G t k

theorem nth_ne_zero (k : Nat) : Nat.nth Nat.Prime k ≠ 0 := by
  first
    | exact (Nat.prime_nth_prime k).ne_zero
    | exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k).ne_zero

theorem count_succ_pos (n : Nat) (h : Nat.Prime n) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
  rw [Nat.count_succ, if_pos h]

theorem count_succ_neg (n : Nat) (h : ¬ Nat.Prime n) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n := by
  rw [Nat.count_succ, if_neg h]

theorem walk_spec (t : Nat → Nat → Bool) : ∀ f n prev acc, Inv t n prev acc →
    ∃ p', Inv t (n + f) p' (walk t f n prev acc) := by
  intro f
  induction f with
  | zero =>
    intro n prev acc h
    exact ⟨prev, h⟩
  | succ f ih =>
    intro n prev acc h
    have e : n + (f + 1) = (n + 1) + f := by omega
    rw [e]
    show ∃ p', Inv t (n + 1 + f) p'
      (if pb n = true then
        (if prev = 0 then walk t f (n + 1) n acc
         else if t prev n = true then walk t f (n + 1) n (acc + 1)
         else walk t f (n + 1) n acc)
       else walk t f (n + 1) prev acc)
    by_cases hp : pb n = true
    · rw [if_pos hp]
      have hpr : Nat.Prime n := pb_sound n hp
      have hc : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := count_succ_pos n hpr
      have hn : Nat.nth Nat.Prime (Nat.count Nat.Prime n) = n := Nat.nth_count hpr
      rcases h with ⟨h0, hprev, hacc⟩ | ⟨k, hk, hprev, hacc⟩
      · rw [if_pos hprev]
        apply ih
        right
        refine ⟨0, ?_, ?_, ?_⟩
        · rw [hc, h0]
        · rw [h0] at hn
          exact hn.symm
        · rw [hacc]
          exact (G_zero t).symm
      · have hne : prev ≠ 0 := by
          rw [hprev]
          exact nth_ne_zero k
        rw [if_neg hne]
        rw [hk] at hn
        by_cases ht : t prev n = true
        · rw [if_pos ht]
          apply ih
          right
          refine ⟨k + 1, by rw [hc, hk], hn.symm, ?_⟩
          rw [G_succ, ← hprev, hn, if_pos ht, hacc]
        · rw [if_neg ht]
          apply ih
          right
          refine ⟨k + 1, by rw [hc, hk], hn.symm, ?_⟩
          rw [G_succ, ← hprev, hn, if_neg ht, Nat.add_zero]
          exact hacc
    · rw [if_neg hp]
      apply ih
      have hc : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n :=
        count_succ_neg n (fun hh => hp (pb_complete n hh))
      unfold Inv
      rw [hc]
      exact h

/-- Bool count of primes below a bound. -/
def cntB : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | f + 1, n, k =>
    if pb n = true then (if k + 1 = 0 then 0 else cntB f (n + 1) (k + 1))
    else cntB f (n + 1) k

theorem cntB_spec : ∀ f n, cntB f n (Nat.count Nat.Prime n) = Nat.count Nat.Prime (n + f) := by
  intro f
  induction f with
  | zero =>
    intro n
    rfl
  | succ f ih =>
    intro n
    have e : n + (f + 1) = (n + 1) + f := by omega
    rw [e]
    show (if pb n = true then
        (if Nat.count Nat.Prime n + 1 = 0 then 0
         else cntB f (n + 1) (Nat.count Nat.Prime n + 1))
      else cntB f (n + 1) (Nat.count Nat.Prime n)) = Nat.count Nat.Prime (n + 1 + f)
    by_cases hp : pb n = true
    · rw [if_pos hp, if_neg (Nat.succ_ne_zero _), ← count_succ_pos n (pb_sound n hp)]
      exact ih (n + 1)
    · rw [if_neg hp, ← count_succ_neg n (fun hh => hp (pb_complete n hh))]
      exact ih (n + 1)

theorem cnt_val : cntB 48620 0 0 = 5001 := by decide +kernel

theorem count_val : Nat.count Nat.Prime 48620 = 5001 := by
  have h := cntB_spec 48620 0
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  rw [h0, Nat.zero_add] at h
  rw [← h]
  exact cnt_val

theorem walk_eq (t : Nat → Nat → Bool) : walk t 48620 0 0 0 = G t 5000 := by
  have h0 : Inv t 0 0 0 := Or.inl ⟨Nat.count_zero _, rfl, rfl⟩
  obtain ⟨p', hI⟩ := walk_spec t 48620 0 0 0 h0
  rw [Nat.zero_add] at hI
  rcases hI with ⟨hz, _, _⟩ | ⟨k, hk, _, hacc⟩
  · rw [count_val] at hz
    omega
  · rw [count_val] at hk
    have hk' : k = 5000 := by omega
    rw [hk'] at hacc
    exact hacc

def tm (c : Nat) : Nat → Nat → Bool := fun a b => may (a * b + c)

def tp (c : Nat) : Nat → Nat → Bool := fun a b => pb (a * b + c)

theorem count_le (c : Nat) : OMA.S_oeis_a229570.count c ≤ G (tm c) 5000 := by
  unfold OMA.S_oeis_a229570.count G
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, may_of_prime _ hi.2⟩

theorem count_ge (c : Nat) : G (tp c) 5000 ≤ OMA.S_oeis_a229570.count c := by
  unfold OMA.S_oeis_a229570.count G
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, pb_sound _ hi.2⟩

theorem chk_upper : ∀ c, c < 100 → (c = 30 ∨ c ≤ 1 ∨ walk (tm c) 48620 0 0 0 ≤ 922) := by
  decide +kernel

theorem chk_lower : 923 ≤ walk (tp 30) 48620 0 0 0 := by decide +kernel

end A229570Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a229570.main := by
  intro c h1 h100 h30
  have hup := A229570Aux.chk_upper c h100
  have hlo := A229570Aux.chk_lower
  rw [A229570Aux.walk_eq] at hlo
  have hge := A229570Aux.count_ge 30
  have hle := A229570Aux.count_le c
  rcases hup with h | h | h
  · exact absurd h h30
  · omega
  · rw [A229570Aux.walk_eq] at h
    omega
