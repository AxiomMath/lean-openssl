module

@[expose] public section

/-!
# Primes and prime fields, from scratch

For a prime `p`, `GF p` has Lean's `Lean.Grind.Field` structure, so that `grind` can prove
polynomial identities in it. The Pocklington check takes any `pow`, so that the kernel can use
core's square-and-multiply `Nat.powMod`.
-/

namespace Spec.PrimeField

/-! ## Primes -/

/-- `n` is prime: at least 2, and its only divisors are `1` and itself. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · exact .inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ r, IsPrime r ∧ r ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun m hm => ?_⟩
        apply Classical.byContradiction
        intro hne
        exact hno ⟨m, hm, fun h => hne (.inl h), fun h => hne (.inr h)⟩
      obtain ⟨m, hm, hm1, hmn⟩ := this
      have hm0 : m ≠ 0 := by
        rintro rfl; rw [Nat.zero_dvd] at hm; omega
      have hmle := Nat.le_of_dvd (by omega) hm
      obtain ⟨r, hr, hrm⟩ := ih m (by omega) (by omega)
      exact ⟨r, hr, Nat.dvd_trans hrm hm⟩

/-- A number that is not prime has a prime divisor whose square is at most it. -/
theorem exists_small_prime_dvd (n : Nat) (hn : 2 ≤ n) (hp : ¬ IsPrime n) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  have : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
    apply Classical.byContradiction
    intro hno
    apply hp
    refine ⟨hn, fun m hm => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hno ⟨m, hm, fun h => hne (.inl h), fun h => hne (.inr h)⟩
  obtain ⟨m, ⟨k, hk⟩, hm1, hmn⟩ := this
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · simp at hk; omega
    · exact absurd rfl hm1
    · omega
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; exact absurd hk.symm hmn
    · omega
  by_cases hle : m ≤ k
  · obtain ⟨r, hr, hrm⟩ := exists_prime_dvd m hm2
    have hrle := Nat.le_of_dvd (by omega) hrm
    refine ⟨r, hr, Nat.dvd_trans hrm ⟨k, hk⟩, ?_⟩
    rw [hk]; exact Nat.mul_le_mul hrle (by omega)
  · obtain ⟨r, hr, hrk⟩ := exists_prime_dvd k hk2
    have hrle := Nat.le_of_dvd (by omega) hrk
    refine ⟨r, hr, Nat.dvd_trans hrk ⟨m, by rw [hk, Nat.mul_comm]⟩, ?_⟩
    rw [hk]; exact Nat.mul_le_mul (by omega) hrle

/-! ## Binomial coefficients, and Fermat's little theorem -/

/-- `n choose k`, by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [choose]; rw [choose_self n, choose_eq_zero_of_lt (by omega)]

theorem succ_mul_choose_succ : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h := succ_mul_choose_succ n 0
    simp only [choose] at h ⊢
    simp only [Nat.zero_add, Nat.one_mul, Nat.mul_one] at h ⊢
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_succ n k
    have h2 := succ_mul_choose_succ n (k + 1)
    have e : choose (n + 1 + 1) (k + 1 + 1) = choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1) :=
      rfl
    have e' : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [e, Nat.mul_add, h2, e']
    rw [e'] at h1
    grind

/-- A finite sum `f 0 + … + f (n-1)`. -/
def bsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum f n + f n

theorem bsum_shift (f : Nat → Nat) : ∀ n, bsum f (n + 1) = f 0 + bsum (fun k => f (k + 1)) n
  | 0 => by simp [bsum]
  | n + 1 => by
    rw [bsum, bsum_shift f n, bsum]; omega

theorem bsum_add (f g : Nat → Nat) : ∀ n, bsum (fun k => f k + g k) n = bsum f n + bsum g n
  | 0 => rfl
  | n + 1 => by simp only [bsum]; rw [bsum_add f g n]; omega

theorem bsum_mul (f : Nat → Nat) (c : Nat) : ∀ n, bsum f n * c = bsum (fun k => f k * c) n
  | 0 => by simp [bsum]
  | n + 1 => by simp only [bsum]; rw [Nat.add_mul, bsum_mul f c n]

theorem bsum_congr {f g : Nat → Nat} : ∀ {n}, (∀ k, k < n → f k = g k) → bsum f n = bsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bsum]
    rw [bsum_congr (fun k hk => h k (by omega)), h n (by omega)]

theorem bsum_dvd {f : Nat → Nat} {m : Nat} : ∀ {n}, (∀ k, k < n → m ∣ f k) → m ∣ bsum f n
  | 0, _ => Nat.dvd_zero m
  | n + 1, h => by
    simp only [bsum]
    exact Nat.dvd_add (bsum_dvd (fun k hk => h k (by omega))) (h n (by omega))

/-- The binomial theorem, for `(x + 1)^n`. -/
theorem add_one_pow (x : Nat) : ∀ n, (x + 1) ^ n = bsum (fun k => choose n k * x ^ k) (n + 1)
  | 0 => by simp [bsum, choose]
  | n + 1 => by
    rw [Nat.pow_succ, add_one_pow x n, Nat.mul_add, Nat.mul_one, bsum_mul]
    rw [bsum_shift (fun k => choose (n + 1) k * x ^ k) (n + 1)]
    have hpascal : bsum (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
        = bsum (fun k => choose n k * x ^ k * x) (n + 1)
          + bsum (fun k => choose n (k + 1) * x ^ (k + 1)) (n + 1) := by
      rw [← bsum_add]
      apply bsum_congr
      intro k _
      simp only [choose, Nat.add_mul, Nat.pow_succ, Nat.mul_assoc]
    rw [hpascal]
    have hlow : bsum (fun k => choose n k * x ^ k) (n + 1)
        = 1 + bsum (fun k => choose n (k + 1) * x ^ (k + 1)) (n + 1) := by
      rw [bsum_shift, bsum]
      simp only [choose, Nat.pow_zero, Nat.mul_one]
      rw [choose_eq_zero_of_lt (by omega : n < n + 1), Nat.zero_mul, Nat.add_zero]
    rw [hlow]
    simp only [choose, Nat.pow_zero, Nat.mul_one]
    omega

theorem IsPrime.dvd_choose {p k : Nat} (hp : IsPrime p) (h0 : 0 < k) (hk : k < p) :
    p ∣ choose p k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h := succ_mul_choose_succ q j
  have hdvd : q + 1 ∣ (j + 1) * choose (q + 1) (j + 1) := ⟨choose q j, h⟩
  rcases hp.dvd_mul hdvd with h1 | h1
  · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
  · exact h1

/-- Fermat's little theorem, `a^p ≡ a (mod p)`. -/
theorem IsPrime.pow_mod_self {p : Nat} (hp : IsPrime p) : ∀ a, a ^ p % p = a % p
  | 0 => by rw [Nat.zero_pow (by have := hp.two_le; omega)]
  | a + 1 => by
    have ih := IsPrime.pow_mod_self hp a
    have h2 := hp.two_le
    rw [add_one_pow, bsum_shift, show p = (p - 1) + 1 by omega, bsum]
    rw [show p - 1 + 1 = p by omega]
    simp only [choose, Nat.pow_zero, Nat.mul_one, choose_self, Nat.one_mul]
    have hmid : p ∣ bsum (fun k => choose p (k + 1) * a ^ (k + 1)) (p - 1) :=
      bsum_dvd fun k hk => Nat.dvd_mul_right_of_dvd (hp.dvd_choose (by omega) (by omega)) _
    obtain ⟨t, ht⟩ := hmid
    rw [ht]
    have : 1 + (p * t + a ^ p) = (1 + a ^ p) + p * t := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod, Nat.add_comm]

/-- Fermat's little theorem: `a^(p-1) ≡ 1 (mod p)` when `p ∤ a`. -/
theorem IsPrime.fermat {p a : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) : a ^ (p - 1) % p = 1 := by
  have h2 := hp.two_le
  have hcop := hp.coprime_of_not_dvd ha
  have hf := hp.pow_mod_self a
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have ha0 : 0 < a := by
    rcases a with _ | a
    · exact absurd (Nat.dvd_zero _) ha
    · omega
  have hpow : 1 ≤ a ^ q := Nat.pow_pos ha0
  have hge : a ≤ a ^ (q + 1) := by
    have := Nat.mul_le_mul_left a hpow
    rw [Nat.mul_one, ← Nat.pow_succ'] at this
    exact this
  have hsub : (a ^ (q + 1) - a) % (q + 1) = 0 := Nat.sub_mod_eq_zero_of_mod_eq hf
  have hfac : a ^ (q + 1) - a = a * (a ^ q - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_succ']
  rw [hfac] at hsub
  have hd : q + 1 ∣ a ^ q - 1 := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
  obtain ⟨t, ht⟩ := hd
  have : a ^ q = 1 + (q + 1) * t := by omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ## Pocklington's criterion -/

theorem pow_gcd_mod_eq_one {a r : Nat} (hr : 2 ≤ r) :
    ∀ m k, a ^ m % r = 1 → a ^ k % r = 1 → a ^ Nat.gcd m k % r = 1 := by
  intro m k
  induction m, k using Nat.gcd.induction with
  | H0 k => intro _ hk; rw [Nat.gcd_zero_left]; exact hk
  | H1 m k hm ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    apply ih _ h1
    have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    rw [hk, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, h1, Nat.one_pow,
      Nat.mod_eq_of_lt (by omega : 1 < r), Nat.one_mul, Nat.mod_mod] at h2
    exact h2

theorem pow_mul_mod_eq_one {a r m : Nat} (hr : 2 ≤ r) (h : a ^ m % r = 1) (t : Nat) :
    a ^ (m * t) % r = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < r)]

/-- Pairwise coprimality of a list, as a check. -/
def pairwiseCoprime : List Nat → Bool
  | [] => true
  | q :: qs => qs.all (fun q' => Nat.gcd q q' == 1) && pairwiseCoprime qs

/-- The product of a list. -/
def listProd : List Nat → Nat
  | [] => 1
  | q :: qs => q * listProd qs

theorem dvd_listProd : ∀ {qs : List Nat} {q : Nat}, q ∈ qs → q ∣ listProd qs
  | _ :: _, _, .head _ => Nat.dvd_mul_right _ _
  | _ :: _, _, .tail _ h => Nat.dvd_trans (dvd_listProd h) (Nat.dvd_mul_left _ _)

theorem listProd_dvd : ∀ {qs : List Nat} {m : Nat}, pairwiseCoprime qs = true →
    (∀ q ∈ qs, q ∣ m) → listProd qs ∣ m
  | [], _, _, _ => Nat.one_dvd _
  | q :: qs, m, hc, hd => by
    simp only [pairwiseCoprime, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    simp only [listProd]
    have hcop : Nat.Coprime q (listProd qs) := by
      clear hd
      induction qs with
      | nil => exact Nat.coprime_one_right q
      | cons q' qs ih =>
        simp only [listProd]
        simp only [List.mem_cons, forall_eq_or_imp, pairwiseCoprime, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq] at hc
        exact Nat.Coprime.mul_right hc.1.1 (ih ⟨hc.1.2, hc.2.2⟩)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (List.mem_cons_self ..))
      (listProd_dvd hc.2 (fun q' h => hd q' (List.mem_cons_of_mem _ h)))

/-- The checkable part of a Pocklington certificate for `n`; each `q` is proved prime separately. -/
def pocklingtonCheck (pow : Nat → Nat → Nat → Nat) (n : Nat) (qs : List (Nat × Nat)) :
    Bool :=
  2 ≤ n && (n - 1) % listProd (qs.map Prod.fst) == 0
    && n < listProd (qs.map Prod.fst) * listProd (qs.map Prod.fst)
    && pairwiseCoprime (qs.map Prod.fst)
    && qs.all (fun (q, a) => pow a (n - 1) n == 1
        && Nat.gcd (pow a ((n - 1) / q) n + n - 1) n == 1)

/-- Pocklington's criterion; for core's `Nat.powMod`, `hpow` is `Nat.powMod_def`. -/
theorem IsPrime.of_pocklington {pow : Nat → Nat → Nat → Nat}
    (hpow : ∀ b e m, m ≠ 0 → pow b e m = b ^ e % m) (n : Nat) (qs : List (Nat × Nat))
    (hprime : ∀ x ∈ qs, IsPrime x.1) (hc : pocklingtonCheck pow n qs = true) : IsPrime n := by
  simp only [pocklingtonCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hn2, hdiv⟩, hsq⟩, hcop⟩, hall⟩ := hc
  have hn0 : n ≠ 0 := by omega
  apply Classical.byContradiction
  intro hnp
  obtain ⟨r, hr, hrn, hrr⟩ := exists_small_prime_dvd n hn2 hnp
  have hr2 := hr.two_le
  have hq : ∀ q ∈ qs.map Prod.fst, q ∣ r - 1 := by
    intro q hqmem
    obtain ⟨⟨q', a⟩, hmem, rfl⟩ := List.mem_map.mp hqmem
    obtain ⟨h1, h2⟩ := hall (q', a) hmem
    rw [hpow _ _ _ hn0] at h1 h2
    have hqp := hprime (q', a) hmem
    simp only at hqp h1 h2 ⊢
    have hr1 : a ^ (n - 1) % r = 1 := by
      have := Nat.mod_mod_of_dvd (a ^ (n - 1)) hrn
      rw [← this, h1, Nat.mod_eq_of_lt (by omega)]
    have hra : ¬ r ∣ a := by
      intro hra
      have hsplit : a ^ (n - 1) = a * a ^ (n - 2) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have : r ∣ a ^ (n - 1) := hsplit ▸ Nat.dvd_mul_right_of_dvd hra _
      rw [Nat.dvd_iff_mod_eq_zero] at this; omega
    have hferm := hr.fermat hra
    have hg := pow_gcd_mod_eq_one hr2 _ _ hr1 hferm
    apply Classical.byContradiction
    intro hnq
    have hqd : q' ∣ n - 1 := by
      have hFd : listProd (qs.map Prod.fst) ∣ n - 1 := Nat.dvd_of_mod_eq_zero hdiv
      exact Nat.dvd_trans (dvd_listProd (List.mem_map_of_mem (f := Prod.fst) hmem)) hFd
    obtain ⟨M, hM⟩ := hqd
    have hcq : Nat.Coprime q' (r - 1) := hqp.coprime_of_not_dvd hnq
    have hgM : Nat.gcd (n - 1) (r - 1) ∣ M := by
      rw [hM, Nat.Coprime.gcd_mul_left_cancel M hcq]
      exact Nat.gcd_dvd_left M (r - 1)
    obtain ⟨t, ht⟩ := hgM
    have haM : a ^ M % r = 1 := by rw [ht]; exact pow_mul_mod_eq_one hr2 hg t
    have hq0 : 0 < q' := by have := hqp.two_le; omega
    have hMeq : (n - 1) / q' = M := by rw [hM, Nat.mul_div_cancel_left _ hq0]
    rw [hMeq] at h2
    have hmodr : (a ^ M % n) % r = 1 := by rw [Nat.mod_mod_of_dvd _ hrn, haM]
    have hpos : 1 ≤ a ^ M % n := by
      rcases Nat.eq_zero_or_pos (a ^ M % n) with h0 | h0
      · rw [h0] at hmodr; simp at hmodr
      · exact h0
    have hdvd1 : r ∣ a ^ M % n - 1 := by
      have := Nat.div_add_mod (a ^ M % n) r
      rw [hmodr] at this
      exact ⟨(a ^ M % n) / r, by omega⟩
    have hdvd2 : r ∣ a ^ M % n + n - 1 := by
      have : a ^ M % n + n - 1 = (a ^ M % n - 1) + n := by omega
      rw [this]; exact Nat.dvd_add hdvd1 hrn
    have := Nat.dvd_gcd hdvd2 hrn
    rw [h2] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  have hF := listProd_dvd hcop hq
  have hFle := Nat.le_of_dvd (by omega) hF
  have : listProd (qs.map Prod.fst) * listProd (qs.map Prod.fst) ≤ r * r :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Trial division: no divisor `m` with `start ≤ m` and `m * m ≤ n`. -/
def trialAux (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m => if n < m * m then true else n % m != 0 && trialAux n fuel (m + 1)

theorem trialAux_sound (n : Nat) : ∀ fuel m, trialAux n fuel m = true →
    ∀ k, m ≤ k → k * k ≤ n → n % k ≠ 0
  | 0, _, h => by simp [trialAux] at h
  | fuel + 1, m, h => by
    intro k hk hkk
    simp only [trialAux] at h
    split at h
    · next hlt =>
      have : m * m ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h.1
      · exact trialAux_sound n fuel (m + 1) h.2 k hlt hkk

/-- Trial division proves a small number prime. -/
theorem IsPrime.of_trial (n : Nat) (h : (2 ≤ n && trialAux n n 2) = true) : IsPrime n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  apply Classical.byContradiction
  intro hnp
  obtain ⟨r, hr, hrn, hrr⟩ := exists_small_prime_dvd n h.1 hnp
  exact trialAux_sound n n 2 h.2 r hr.two_le hrr (Nat.mod_eq_zero_of_dvd hrn)

/-- Pocklington's criterion with core's `Nat.powMod`, as the prime certificates use it. -/
theorem IsPrime.of_pocklington_powMod (n : Nat) (qs : List (Nat × Nat))
    (hprime : ∀ x ∈ qs, IsPrime x.1) (hc : pocklingtonCheck Nat.powMod n qs = true) :
    IsPrime n :=
  IsPrime.of_pocklington (fun b e m _ => Nat.powMod_def b e m) n qs hprime hc

/-! ## Powers in a commutative semiring -/

open Lean.Grind in
theorem pow_mul' {α : Type} [CommSemiring α] (a : α) (m : Nat) :
    ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by
    rw [Nat.mul_succ, Semiring.pow_add, pow_mul' a m n, Semiring.pow_succ]

open Lean.Grind in
theorem mul_pow' {α : Type} [CommSemiring α] (a b : α) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one]
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, mul_pow' a b n]
    grind

open Lean.Grind in
theorem zero_pow' {α : Type} [CommSemiring α] (n : Nat) : (0 : α) ^ (n + 1) = 0 := by
  rw [Semiring.pow_succ, Semiring.mul_zero]

/-! ## The field `GF p = ℤ/pℤ` -/

/-- A modulus known to be prime: what turns `GF p` into a field. -/
class PrimeModulus (p : Nat) : Prop where
  prime : IsPrime p

instance (p : Nat) [h : PrimeModulus p] : NeZero p := ⟨by have := h.prime.two_le; omega⟩

/-- The integers modulo `p`, a type of its own so that `Fin`'s lemmas and coercions stay out of
the way. -/
def GF (p : Nat) : Type := Fin p

namespace GF

variable {p : Nat}

instance [NeZero p] : Lean.Grind.CommRing (GF p) := inferInstanceAs (Lean.Grind.CommRing (Fin p))
instance [NeZero p] : Lean.Grind.IsCharP (GF p) p :=
  inferInstanceAs (Lean.Grind.IsCharP (Fin p) p)
instance : DecidableEq (GF p) := inferInstanceAs (DecidableEq (Fin p))
instance [NeZero p] : NatCast (GF p) := Lean.Grind.Semiring.natCast

/-- The representative in `[0, p)`. -/
def val (x : GF p) : Nat := Fin.val (n := p) x

theorem val_lt (x : GF p) : x.val < p := Fin.isLt x

theorem ext {x y : GF p} (h : x.val = y.val) : x = y := Fin.ext h

section
variable [NeZero p]

theorem val_natCast (n : Nat) : ((n : GF p)).val = n % p := rfl

theorem natCast_val (x : GF p) : ((x.val : Nat) : GF p) = x :=
  ext (by rw [val_natCast, Nat.mod_eq_of_lt (val_lt x)])

theorem val_zero : (0 : GF p).val = 0 := Nat.zero_mod p

theorem natCast_mod (n : Nat) : ((n % p : Nat) : GF p) = (n : GF p) :=
  ext (by rw [val_natCast, val_natCast, Nat.mod_mod])

theorem natCast_eq_natCast_iff {a b : Nat} : (a : GF p) = (b : GF p) ↔ a % p = b % p :=
  ⟨fun h => by rw [← val_natCast, ← val_natCast, h],
   fun h => ext (by rw [val_natCast, val_natCast, h])⟩

theorem eq_zero_iff (x : GF p) : x = 0 ↔ x.val = 0 :=
  ⟨fun h => h ▸ val_zero, fun h => ext (h.trans val_zero.symm)⟩

/-- Two reduced representatives are equal exactly when they are equal in `GF p`. -/
theorem eq_of_natCast_eq {a b : Nat} (ha : a < p) (hb : b < p)
    (h : (a : GF p) = (b : GF p)) : a = b := by
  rw [natCast_eq_natCast_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

theorem val_of_lt {a : Nat} (ha : a < p) : ((a : GF p)).val = a := by
  rw [val_natCast, Nat.mod_eq_of_lt ha]

/-! ### `Nat` arithmetic modulo `p` is arithmetic in `GF p` -/

theorem natCast_mul_mod (a b : Nat) : ((a * b % p : Nat) : GF p) = (a : GF p) * (b : GF p) := by
  rw [natCast_mod, Lean.Grind.Semiring.natCast_mul]

theorem natCast_add_mod (a b : Nat) : (((a + b) % p : Nat) : GF p) = (a : GF p) + (b : GF p) := by
  rw [natCast_mod, Lean.Grind.Semiring.natCast_add]

theorem natCast_sub_mod (a b : Nat) :
    (((a + p - b % p) % p : Nat) : GF p) = (a : GF p) - (b : GF p) := by
  have hlt := Nat.mod_lt b (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [natCast_mod, show a + p - b % p = a + (p - b % p) by omega,
    Lean.Grind.Semiring.natCast_add]
  have h : ((p - b % p : Nat) : GF p) + (b : GF p) = 0 := by
    rw [← natCast_mod b, ← Lean.Grind.Semiring.natCast_add,
      show p - b % p + b % p = p by omega]
    exact ext (by rw [val_natCast, Nat.mod_self, val_zero])
  grind

/-- The representative of `-x` is `p - x` for `x ≠ 0`. -/
theorem val_neg {x : GF p} (hx : x ≠ 0) : (-x).val = p - x.val := by
  have hv : x.val ≠ 0 := fun h => hx ((eq_zero_iff x).mpr h)
  have hlt := val_lt x
  have : -x = ((p - x.val : Nat) : GF p) := by
    have h0 : ((p - x.val : Nat) : GF p) + ((x.val : Nat) : GF p) = 0 := by
      rw [← Lean.Grind.Semiring.natCast_add, show p - x.val + x.val = p by omega]
      exact ext (by rw [val_natCast, Nat.mod_self, val_zero])
    rw [natCast_val] at h0
    grind
  rw [this, val_of_lt (by omega)]

/-- For odd `p`, `x` and `-x` have different parities unless `x = 0`. -/
theorem val_neg_parity (hodd : p % 2 = 1) {x : GF p} (hx : x ≠ 0) :
    (-x).val % 2 ≠ x.val % 2 := by
  rw [val_neg hx]
  have hlt := val_lt x
  omega

theorem two_ne_zero (h : 2 < p) : (2 : GF p) ≠ 0 := by
  intro h2
  have : ((2 : Nat) : GF p) = ((0 : Nat) : GF p) := by
    rw [← Lean.Grind.Semiring.ofNat_eq_natCast, h2]; rfl
  rw [natCast_eq_natCast_iff, Nat.mod_eq_of_lt h, Nat.zero_mod] at this
  omega

end

/-! ### The field structure, for a prime `p` -/

section
variable [hp : PrimeModulus p]

theorem val_one : (1 : GF p).val = 1 := by
  rw [show (1 : GF p) = ((1 : Nat) : GF p) from Lean.Grind.Semiring.natCast_one.symm, val_natCast]
  exact Nat.mod_eq_of_lt (by have := hp.prime.two_le; omega)

/-- Fermat's little theorem in `GF p`: `x^(p-1) = 1` for `x ≠ 0`. -/
theorem pow_p_sub_one (x : GF p) (hx : x ≠ 0) : x ^ (p - 1) = 1 := by
  have hv : x.val ≠ 0 := fun h => hx ((eq_zero_iff x).mpr h)
  have hnd : ¬ p ∣ x.val := fun h => hv (Nat.eq_zero_of_dvd_of_lt h (val_lt x))
  rw [← natCast_val x, ← Lean.Grind.Semiring.natCast_pow, ← natCast_mod,
    hp.prime.fermat hnd]
  exact ext (by rw [val_natCast, val_one]; exact Nat.mod_eq_of_lt (by have := hp.prime.two_le; omega))

/-- The inverse: `x^(p-2)`, and `0⁻¹ = 0` (as `Lean.Grind.Field` asks). -/
instance : Inv (GF p) := ⟨fun x => if x = 0 then 0 else x ^ (p - 2)⟩
instance : Div (GF p) := ⟨fun a b => a * b⁻¹⟩
/-- Integer powers, as `Lean.Grind.Field` asks for them. -/
instance instZPow : HPow (GF p) Int (GF p) := ⟨fun a n => match n with
  | .ofNat k => a ^ k
  | .negSucc k => (a ^ (k + 1))⁻¹⟩

/-- The inverse of a nonzero element is its `(p-2)`-th power, as in RFC 8032 §5.1.1 and
FIPS 186-5. -/
theorem inv_eq_pow {x : GF p} (hx : x ≠ 0) : x⁻¹ = x ^ (p - 2) := by
  show (if x = 0 then 0 else x ^ (p - 2)) = _
  simp [hx]

theorem inv_zero' : (0 : GF p)⁻¹ = 0 := by
  show (if (0 : GF p) = 0 then 0 else _) = 0
  simp

theorem mul_inv_cancel' {a : GF p} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [inv_eq_pow h, Lean.Grind.CommSemiring.mul_comm, ← Lean.Grind.Semiring.pow_succ,
    show p - 2 + 1 = p - 1 by have := hp.prime.two_le; omega]
  exact pow_p_sub_one a h

theorem zero_ne_one' : (0 : GF p) ≠ 1 := by
  intro h; have := congrArg val h; rw [val_zero, val_one] at this; omega

theorem inv_inv' (b : GF p) : (b⁻¹)⁻¹ = b := by
  by_cases hb : b = 0
  · rw [hb, inv_zero', inv_zero']
  · have h1 := mul_inv_cancel' hb
    have hb' : b⁻¹ ≠ 0 := fun h => by
      rw [h, Lean.Grind.Semiring.mul_zero] at h1; exact zero_ne_one' h1
    have h2 := mul_inv_cancel' hb'
    calc b⁻¹⁻¹ = (b * b⁻¹) * b⁻¹⁻¹ := by rw [h1, Lean.Grind.Semiring.one_mul]
      _ = b * (b⁻¹ * b⁻¹⁻¹) := Lean.Grind.Semiring.mul_assoc _ _ _
      _ = b := by rw [h2, Lean.Grind.Semiring.mul_one]

instance : Lean.Grind.Field (GF p) where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one'
  inv_zero := inv_zero'
  mul_inv_cancel h := mul_inv_cancel' h
  zpow_zero a := Lean.Grind.Semiring.pow_zero a
  zpow_succ a n := Lean.Grind.Semiring.pow_succ a n
  zpow_neg a n := by
    match n with
    | .ofNat 0 =>
      show a ^ (0 : Nat) = (a ^ (0 : Nat))⁻¹
      rw [Lean.Grind.Semiring.pow_zero]
      exact (inv_eq_pow (Ne.symm zero_ne_one')).trans (Lean.Grind.Semiring.one_pow _) |>.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k =>
      show a ^ (k + 1 : Nat) = ((a ^ (k + 1 : Nat))⁻¹)⁻¹
      rw [inv_inv']

/-- The square roots of `x²` are `x` and `-x`. -/
theorem sq_eq_sq {r x : GF p} (h : r * r = x * x) : r = x ∨ r = -x := by
  have : (r - x) * (r + x) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with h1 | h1
  · left; grind
  · right; grind

/-- Euler's criterion, the easy half: for odd `p`, `z^((p-1)/2)` is `1` or `-1`. -/
theorem pow_half_eq (hodd : p % 2 = 1) (z : GF p) (hz : z ≠ 0) :
    z ^ ((p - 1) / 2) = 1 ∨ z ^ ((p - 1) / 2) = -1 := by
  have h : z ^ ((p - 1) / 2) * z ^ ((p - 1) / 2) = 1 * 1 := by
    rw [← Lean.Grind.Semiring.pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega,
      pow_p_sub_one z hz, Lean.Grind.Semiring.mul_one]
  exact sq_eq_sq h

end

end GF

end Spec.PrimeField
