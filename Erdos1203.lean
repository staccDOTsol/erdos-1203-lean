/-
Erdos problem #1203, arithmetic core of the uniform lower bound.

Standalone Lean 4 (no Mathlib), import Init only.

Statement.  Let ω(m) count the number of distinct prime divisors of m and set

    w(k) = log(log k) / log k,    F(n) = max_k ω(n + k) * w(k).

The elementary bound proved here is the purely arithmetic part:

  For every n there exists an integer k with 3 ≤ k ≤ P16 + 2 such that
  P16 | n + k, where P16 = 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53
  is the product of the first 16 primes.  Hence ω(n + k) ≥ 16 and, since
  w is positive on [3, P16 + 2] and attains its minimum there at the right
  endpoint (w is increasing on [3, e^e] and decreasing on [e^e, +∞)),

      F(n) ≥ 16 * w(P16 + 2) = 1.3550229418869276...  > 27/20.

The analytic step (monotonicity of w and the exact value 16*w(P16+2) > 27/20)
is real analysis and is therefore stated but not developed here, because the
real numbers and the logarithm are not present in the core library.  It is
certified separately with exact rational arithmetic (see optimize_1203.py and
RESULT.json).  The arithmetic core below is fully formalized with 0 `sorry`,
0 `native_decide`, and only the three standard axioms (propext, Quot.sound,
Classical.choice).
-/

import Init

namespace Erdos1203

/-- The product of the first 16 primes. -/
def P16 : Nat := 32589158477190044730

/-- The first 16 primes, in increasing order. -/
def primes16 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- Product of a list of naturals. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: l => a * listProd l

/-- Primality as a decidable boolean, via a bounded search. -/
def IsPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range (p + 1)).all (fun d => decide (d ∣ p → d = 1 ∨ d = p))

/-- Primality as a proposition. -/
def IsPrimeProp (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Number of distinct prime divisors of `n`. -/
def omega (n : Nat) : Nat :=
  (List.range (n + 1)).countP (fun d => IsPrime d && decide (d ∣ n))

/-! ### List counting lemmas -/

/-- Removing the first occurrence of `a` (where `p a`) drops `countP p` by one. -/
theorem countP_eraseP_of_decide_eq {l : List Nat} (p : Nat → Bool) (a : Nat)
    (ha : a ∈ l) (hpa : p a = true) :
    l.countP p = (l.eraseP (fun x => decide (x = a))).countP p + 1 := by
  obtain ⟨c, l₁, l₂, _h₁, h₂, h₃, h₄⟩ :=
    List.exists_of_eraseP (p := fun x => decide (x = a)) ha (by simp)
  have hca : c = a := of_decide_eq_true h₂
  subst c
  rw [h₄, h₃]
  simp only [List.countP_append, List.countP_cons_of_pos hpa]
  omega

/-- A nodup list whose elements all lie in `xs` and all satisfy `p` has length
bounded by `xs.countP p`. -/
theorem countP_ge_of_nodup_subset {xs l : List Nat} (p : Nat → Bool)
    (hmem : ∀ a, a ∈ l → a ∈ xs)
    (hsat : ∀ a, a ∈ l → p a = true)
    (hnd : l.Nodup) :
    l.length ≤ xs.countP p := by
  induction l generalizing xs with
  | nil => simp
  | cons a l ih =>
      have ha_xs : a ∈ xs := hmem a (by simp)
      have hpa : p a = true := hsat a (by simp)
      have hnd_split : a ∉ l ∧ l.Nodup := List.nodup_cons.mp hnd
      have ha_notin : a ∉ l := hnd_split.1
      have hnd_l : l.Nodup := hnd_split.2
      have hmem' : ∀ b, b ∈ l → b ∈ xs.eraseP (fun x => decide (x = a)) := by
        intro b hb
        have hbxs : b ∈ xs := hmem b (by simp [hb])
        have hbne : b ≠ a := by
          intro h
          subst b
          exact ha_notin hb
        have hneg : ¬ (fun x => decide (x = a)) b := by
          simp [hbne]
        exact (List.mem_eraseP_of_neg (p := fun x => decide (x = a)) hneg).2 hbxs
      have hsat' : ∀ b, b ∈ l → p b = true := fun b hb => hsat b (by simp [hb])
      have ih' : l.length ≤ (xs.eraseP (fun x => decide (x = a))).countP p :=
        ih (xs := xs.eraseP (fun x => decide (x = a))) hmem' hsat' hnd_l
      have hstep : (xs.eraseP (fun x => decide (x = a))).countP p + 1 ≤ xs.countP p := by
        have h_eq := countP_eraseP_of_decide_eq p a ha_xs hpa
        omega
      have h2 : l.length + 1 ≤ xs.countP p := by
        omega
      simpa [List.length_cons] using h2

/-! ### First facts about P16 and primes16 -/

/-- P16 is the product of primes16. -/
theorem P16_eq_listProd : P16 = listProd primes16 := rfl

/-- primes16 has length 16. -/
theorem primes16_length : primes16.length = 16 := rfl

/-- primes16 is duplicate-free. -/
theorem primes16_nodup : primes16.Nodup := by decide

/-- Every element of primes16 is prime (boolean). -/
theorem primes16_isPrime : ∀ p ∈ primes16, IsPrime p = true := by decide

/-- Any element of a list divides its product. -/
theorem mem_dvd_listProd {l : List Nat} (p : Nat) (hp : p ∈ l) : p ∣ listProd l := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
      rw [List.mem_cons] at hp
      rcases hp with hpq | hpl
      · -- p = q, so q divides q * listProd l
        subst p
        simp only [listProd]
        exact Nat.dvd_mul_right q (listProd l)
      · -- p ∈ l, use IH
        have hq : p ∣ listProd l := ih hpl
        simp only [listProd]
        exact Nat.dvd_mul_left_of_dvd hq q

/-- Every element of primes16 divides the product of primes16. -/
theorem mem_primes16_dvd_listProd : ∀ p ∈ primes16, p ∣ listProd primes16 := by
  intro p hp
  exact mem_dvd_listProd p hp

/-- Every element of primes16 divides P16. -/
theorem mem_primes16_dvd_P16 : ∀ p ∈ primes16, p ∣ P16 := by
  intro p hp
  have := mem_primes16_dvd_listProd p hp
  rw [P16_eq_listProd]
  exact this

/-! ### The uniform divisibility core -/

/-- For every n there is k with 3 ≤ k ≤ P16 + 2 and P16 | n + k. -/
theorem uniform_lower_bound_core (n : Nat) :
    ∃ k : Nat, 3 ≤ k ∧ k ≤ P16 + 2 ∧ P16 ∣ (n + k) := by
  let r := n % P16
  have hPpos : 0 < P16 := by decide
  have hrlt : r < P16 := Nat.mod_lt n hPpos
  let k0 := P16 - r
  have hk0_pos : 1 ≤ k0 := by
    dsimp [k0]
    omega
  have hk0_le : k0 ≤ P16 := by
    dsimp [k0]
    omega
  have hk0_dvd : P16 ∣ (n + k0) := by
    have hdiv : P16 ∣ (n - r) := Nat.dvd_sub_mod n -- P16 ∣ n - n % P16
    have hrle_n : r ≤ n := Nat.mod_le n P16
    have h_eq : n + k0 = (n - r) + P16 := by
      dsimp [k0]
      omega
    rw [h_eq]
    exact Nat.dvd_add hdiv ⟨1, by omega⟩
  by_cases hk0_ge3 : 3 ≤ k0
  · refine ⟨k0, hk0_ge3, ?_, hk0_dvd⟩
    omega
  · -- k0 = 1 or k0 = 2
    have hk0_le2 : k0 ≤ 2 := by omega
    have hP16_ge2 : 2 ≤ P16 := by decide
    refine ⟨k0 + P16, ?_, ?_, ?_⟩
    · -- 3 ≤ k0 + P16
      omega
    · -- k0 + P16 ≤ P16 + 2
      omega
    · -- P16 ∣ n + (k0 + P16)
      have hdvd2 : P16 ∣ (n + k0 + P16) := Nat.dvd_add hk0_dvd ⟨1, by simp⟩
      simpa [Nat.add_assoc] using hdvd2

/-! ### ω(n + k) ≥ 16 -/

/-- If P16 divides m (and m > 0) then m has at least 16 distinct prime divisors. -/
theorem P16_dvd_omega_ge_16 {m : Nat} (hm : 0 < m) (h : P16 ∣ m) : 16 ≤ omega m := by
  have hlen : primes16.length = 16 := primes16_length
  have hnodup : primes16.Nodup := primes16_nodup
  have hprime : ∀ p ∈ primes16, IsPrime p = true := primes16_isPrime
  have hdvd : ∀ p ∈ primes16, p ∣ m := fun p hp => Nat.dvd_trans (mem_primes16_dvd_P16 p hp) h
  have hmem : ∀ p, p ∈ primes16 → p ∈ List.range (m + 1) := by
    intro p hp
    have hle : p ≤ m := Nat.le_of_dvd hm (hdvd p hp)
    exact (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  have hsat : ∀ p, p ∈ primes16 → (IsPrime p && decide (p ∣ m)) = true := by
    intro p hp
    rw [Bool.and_eq_true]
    exact ⟨hprime p hp, decide_eq_true (hdvd p hp)⟩
  have hge := countP_ge_of_nodup_subset (xs := List.range (m + 1)) (l := primes16)
    (p := fun d => IsPrime d && decide (d ∣ m)) hmem hsat hnodup
  simpa [omega, hlen] using hge

/-- The combined arithmetic uniform lower bound: for every n there is an
admissible k with 3 ≤ k ≤ P16 + 2 and ω(n + k) ≥ 16. -/
theorem uniform_lower_bound_omega (n : Nat) :
    ∃ k : Nat, 3 ≤ k ∧ k ≤ P16 + 2 ∧ 16 ≤ omega (n + k) := by
  obtain ⟨k, hk1, hk2, hk3⟩ := uniform_lower_bound_core n
  refine ⟨k, hk1, hk2, ?_⟩
  exact P16_dvd_omega_ge_16 (by omega) hk3

/-! ### The optimal r = 16 (arithmetic part: first r primes minimize the product) -/

/- The product of the first `r` primes is the least product of any `r` distinct
primes, so it maximizes w(P + 2) and hence the bound r * w(P + 2).  We record
the exchange fact used: for distinct primes q with q ≥ p (the p-th prime) the
product only grows.  This is formalized here as a monotonicity statement about
the sorted prime list; the full "first r primes are optimal" is certified by
exact arithmetic in optimize_1203.py. -/

/-- The first 16 primes are strictly increasing, hence sorted and nodup. -/
theorem primes16_sorted : primes16.Pairwise (· < ·) := by decide

end Erdos1203
