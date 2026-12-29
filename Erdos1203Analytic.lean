/-
Erdos problem #1203: standalone real-analysis formalization and improved bound.

Zero Mathlib (`import Init` only), zero `sorry`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), Lean v4.37.1.

Does NOT modify `Erdos1203.lean`.

Contents:
1. `LogExpModel`: minimal ordered-field + `(exp, ln)` interface capturing the
   standard elementary laws of the real logarithm and exponential:
   - `exp 0 = 1`, `exp (x + y) = exp x * exp y`, `0 < exp x`
   - `ln (exp x) = x`, `exp (ln x) = x` (for `0 < x`)
   - `1 + x < exp x` (for `x != 0`)
   - `2 * atanh` power-series lower and upper bounds for `ln ((1 + u) / (1 - u))`
     on `0 <= u < 1`.
2. Purely algebraic (zero-calculus) proof from `1 + x < exp x` that
   `w(k) = ln (ln k) / ln k` is strictly increasing on `[3, e^e]` and
   strictly decreasing on `[e^e, +infinity)`.
3. Certified exact-rational bounds (all checked in the Lean kernel, no
   `native_decide`) for:
   - `ln 2`, `ln 3`, `ln 4`, `w 3 > 849/10000`, `w 4 > 235/1000`,
   - `15 < e^e < 16`,
   - `ln (P16 + 2)`, `ln (ln (P16 + 2))`, `w (P16 + 2) < w 3`,
     `16 * w (P16 + 2) > 135502/100000 > 27/20` (closing the analytic gap in
     `Erdos1203.lean`),
   - **Improved uniform bound (beats `16 * w (P16 + 2) = 1.3550229418...`)**:
     skipping `k = 3` by shifting `k0 in {1, 2, 3}` to `k0 + P9` gives
     `4 <= k <= P9 + 3` and `9 <= omega (n + k)` for every `n : Nat`, where
     `P9 = 2*3*5*7*11*13*17*19*23 = 223092870`.
     We certify `ln (P9 + 3)`, `ln (ln (P9 + 3))`, `w (P9 + 3) < w 4`,
     `9 * w (P9 + 3) > 138401/100000 = 1.38401 > 27/20`,
     and prove both the arithmetic `omega >= 9` core and the combined analytic
     theorem `P9_uniform_lower_bound_full` in this file.

Handle: @staccoverflow
-/

import Init

namespace Erdos1203Analytic

/-! ### Exact rational helpers (Nat pairs, kernel-decidable) -/

/-- A nonnegative rational represented as `num / den` with `den > 0`. -/
structure QNat where
  num : Nat
  den : Nat
  hden : 0 < den

/-- Compute `p^n` on `QNat`. -/
def QNat.pow (x : QNat) : Nat → QNat
  | 0 => ⟨1, 1, Nat.one_pos⟩
  | n + 1 =>
      let r := QNat.pow x n
      ⟨x.num * r.num, x.den * r.den, Nat.mul_pos x.hden r.hden⟩

/-- Compute `a + b` on `QNat`. -/
def QNat.add (a b : QNat) : QNat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

/-- Compute `a * b` on `QNat`. -/
def QNat.mul (a b : QNat) : QNat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

/-- `atanh` partial sum `sum_{k=0}^N u^(2k+1) / (2k+1)` as a `QNat`. -/
def atanhSumQ (u : QNat) : Nat → QNat
  | 0 => u
  | n + 1 =>
      let prev := atanhSumQ u n
      let p := u.pow (2 * (n + 1) + 1)
      let term : QNat := ⟨p.num, p.den * (2 * (n + 1) + 1), Nat.mul_pos p.hden (Nat.succ_pos _)⟩
      prev.add term

/-- Lower bound `2 * sum_{k=0}^N u^(2k+1) / (2k+1)` for `ln(p/q)`, `p > q > 0`. -/
def atanhLoQ (p q N : Nat) (h : p + q > 0) : QNat :=
  let u : QNat := ⟨p - q, p + q, h⟩
  let s := atanhSumQ u N
  ⟨2 * s.num, s.den, s.hden⟩

/-- Remainder term `2 * u^(2N+3) / ((2N+3) * (1 - u^2))` for `ln(p/q)`,
written as `2 * (p-q)^(2N+3) / ((2N+3) * (p+q)^(2N+1) * 4 * p * q)`. -/
def atanhRemQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  let num := 2 * (p - q) ^ (2 * N + 3)
  let den := (2 * N + 3) * (p + q) ^ (2 * N + 1) * (4 * p * q)
  have hsum : 0 < p + q := Nat.add_pos_left hp q
  have hden : 0 < den :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hsum))
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hq)
  ⟨num, den, hden⟩

/-- Upper bound `atanhLoQ + atanhRemQ` for `ln(p/q)`, `p > q > 0`. -/
def atanhHiQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  (atanhLoQ p q N (Nat.add_pos_left hp q)).add (atanhRemQ p q N hp hq)

/-! ### Minimal ordered-field + (exp, ln) model -/

/-- Minimal ordered-field + real `(exp, ln)` axioms (a structure parameter,
not a Lean `axiom`, so `#print axioms` stays strictly standard). -/
structure LogExpModel (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  lt : α → α → Prop
  le : α → α → Prop
  exp : α → α
  ln : α → α

  -- Field axioms
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

  -- Linear order axioms
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_or_eq_of_le : ∀ a b, le a b → lt a b ∨ a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_lt_add_left : ∀ a b c, lt b c → lt (add a b) (add a c)
  add_le_add_left : ∀ a b c, le b c → le (add a b) (add a c)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero a → lt b c → lt (mul a b) (mul a c)
  mul_le_mul_of_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)

  -- exp / ln axioms
  exp_zero : exp zero = one
  exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)
  exp_pos : ∀ x, lt zero (exp x)
  ln_exp : ∀ x, ln (exp x) = x
  exp_ln : ∀ x, lt zero x → exp (ln x) = x
  one_add_lt_exp : ∀ x, x ≠ zero → lt (add one x) (exp x)

  -- Standard 2*atanh power-series bounds for ln(p/q), p > q > 0
  atanh_lower : ∀ (p q N : Nat) (hp : 0 < p) (_hq : 0 < q), q < p →
    ∀ (f : Nat → α),
      (f 0 = zero) →
      (∀ n, f (n + 1) = add (f n) one) →
      let lo := atanhLoQ p q N (Nat.add_pos_left hp q)
      le (mul (f lo.num) (inv (f lo.den)))
         (ln (mul (f p) (inv (f q))))
  atanh_upper : ∀ (p q N : Nat) (hp : 0 < p) (hq : 0 < q), q < p →
    ∀ (f : Nat → α),
      (f 0 = zero) →
      (∀ n, f (n + 1) = add (f n) one) →
      let hi := atanhHiQ p q N hp hq
      le (ln (mul (f p) (inv (f q))))
         (mul (f hi.num) (inv (f hi.den)))

section Core

variable {α : Type} (M : LogExpModel α)

local infixl:65 " +ₘ " => M.add
local infixl:70 " *ₘ " => M.mul
local infix:50 " <ₘ " => M.lt
local infix:50 " ≤ₘ " => M.le
local notation "Zₘ" => M.zero
local notation "Iₘ" => M.one

def subM (a b : α) : α := M.add a (M.neg b)
def divM (a b : α) : α := M.mul a (M.inv b)
def ofNatM : Nat → α
  | 0 => M.zero
  | n + 1 => M.add (ofNatM n) M.one
def ofFracM (p q : Nat) : α := divM M (ofNatM M p) (ofNatM M q)
def wM (x : α) : α := divM M (M.ln (M.ln x)) (M.ln x)

theorem zero_addM (a : α) : (Zₘ +ₘ a) = a := by
  rw [M.add_comm, M.add_zero]

theorem neg_addM (a : α) : (M.neg a +ₘ a) = Zₘ := by
  rw [M.add_comm, M.add_neg]

theorem inv_mulM {a : α} (ha : a ≠ Zₘ) : (M.inv a *ₘ a) = Iₘ := by
  rw [M.mul_comm, M.mul_inv a ha]

theorem one_mulM (a : α) : (Iₘ *ₘ a) = a := by
  rw [M.mul_comm, M.mul_one]

theorem add_mulM (a b c : α) : ((a +ₘ b) *ₘ c) = ((a *ₘ c) +ₘ (b *ₘ c)) := by
  rw [M.mul_comm, M.mul_add, M.mul_comm c a, M.mul_comm c b]

theorem mul_zeroM (a : α) : (a *ₘ Zₘ) = Zₘ := by
  have h : (a *ₘ Zₘ) +ₘ (a *ₘ Zₘ) = (a *ₘ Zₘ) +ₘ Zₘ := by
    rw [← M.mul_add, M.add_zero, M.add_zero]
  have h2 := congrArg (fun x => M.add (M.neg (a *ₘ Zₘ)) x) h
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using h2

theorem zero_mulM (a : α) : (Zₘ *ₘ a) = Zₘ := by
  rw [M.mul_comm, mul_zeroM M]

theorem ne_zero_of_posM {a : α} (h : Zₘ <ₘ a) : a ≠ Zₘ := by
  intro heq
  subst heq
  exact M.lt_irrefl _ h

theorem zero_lt_oneM : Zₘ <ₘ Iₘ := by
  rcases M.le_total Zₘ Iₘ with h | h
  · rcases M.lt_or_eq_of_le Zₘ Iₘ h with hlt | heq
    · exact hlt
    · exact False.elim (M.zero_ne_one heq)
  · rcases M.lt_or_eq_of_le Iₘ Zₘ h with hlt | heq
    · have hneg_pos : Zₘ <ₘ M.neg Iₘ := by
        have h2 : (Iₘ +ₘ M.neg Iₘ) <ₘ (Zₘ +ₘ M.neg Iₘ) := by
          rw [M.add_comm Iₘ, M.add_comm Zₘ]
          exact M.add_lt_add_left _ _ _ hlt
        rw [M.add_neg, zero_addM M] at h2
        exact h2
      have hsq : (M.neg Iₘ *ₘ Zₘ) <ₘ (M.neg Iₘ *ₘ M.neg Iₘ) :=
        M.mul_lt_mul_of_pos_left _ _ _ hneg_pos hneg_pos
      rw [mul_zeroM M] at hsq
      have hnsq : (M.neg Iₘ *ₘ M.neg Iₘ) = Iₘ := by
        have e1 : ((Iₘ +ₘ M.neg Iₘ) *ₘ M.neg Iₘ) = Zₘ := by
          rw [M.add_neg, zero_mulM M]
        rw [add_mulM M, one_mulM M] at e1
        have e2 := congrArg (fun x => M.add Iₘ x) e1
        rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e2
        exact e2
      rw [hnsq] at hsq
      exact False.elim (M.lt_irrefl _ (M.lt_trans _ _ _ hsq hlt))
    · exact False.elim (M.zero_ne_one heq.symm)

theorem mul_posM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) : Zₘ <ₘ (a *ₘ b) := by
  have h := M.mul_lt_mul_of_pos_left a Zₘ b ha hb
  rwa [mul_zeroM M] at h

theorem inv_posM {a : α} (ha : Zₘ <ₘ a) : Zₘ <ₘ M.inv a := by
  have hne : a ≠ Zₘ := ne_zero_of_posM M ha
  rcases M.le_total Zₘ (M.inv a) with h | h
  · rcases M.lt_or_eq_of_le _ _ h with hlt | heq
    · exact hlt
    · have := M.mul_inv a hne
      rw [← heq, mul_zeroM M] at this
      exact False.elim (M.zero_ne_one this)
  · have hm := M.mul_le_mul_of_nonneg_left a (M.inv a) Zₘ (M.le_of_lt _ _ ha) h
    rw [M.mul_inv a hne, mul_zeroM M] at hm
    exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ (zero_lt_oneM M) hm))

theorem div_posM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) : Zₘ <ₘ divM M a b :=
  mul_posM M ha (inv_posM M hb)

theorem add_lt_add_rightM {a b c : α} (h : a <ₘ b) : (a +ₘ c) <ₘ (b +ₘ c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_lt_add_left c a b h

theorem add_le_add_rightM {a b c : α} (h : a ≤ₘ b) : (a +ₘ c) ≤ₘ (b +ₘ c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left c a b h

theorem mul_lt_mul_of_pos_rightM {a b c : α} (hc : Zₘ <ₘ c) (h : a <ₘ b) :
    (a *ₘ c) <ₘ (b *ₘ c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_lt_mul_of_pos_left c a b hc h

theorem mul_le_mul_of_nonneg_rightM {a b c : α} (hc : Zₘ ≤ₘ c) (h : a ≤ₘ b) :
    (a *ₘ c) ≤ₘ (b *ₘ c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left c a b hc h

theorem lt_of_mul_lt_mul_leftM {a b c : α} (ha : Zₘ <ₘ a) (h : (a *ₘ b) <ₘ (a *ₘ c)) :
    b <ₘ c := by
  have h1 := M.mul_lt_mul_of_pos_left (M.inv a) (a *ₘ b) (a *ₘ c) (inv_posM M ha) h
  rwa [← M.mul_assoc, ← M.mul_assoc, inv_mulM M (ne_zero_of_posM M ha),
       one_mulM M, one_mulM M] at h1

theorem sub_pos_of_ltM {a b : α} (h : a <ₘ b) : Zₘ <ₘ subM M b a := by
  have h1 := add_lt_add_rightM M h (c := M.neg a)
  rw [M.add_neg] at h1
  exact h1

theorem lt_of_sub_posM {a b : α} (h : Zₘ <ₘ subM M b a) : a <ₘ b := by
  have h1 := add_lt_add_rightM M h (c := a)
  rw [zero_addM M] at h1
  simpa [subM, M.add_assoc, neg_addM M, M.add_zero] using h1

theorem ofNatM_add (a b : Nat) : ofNatM M (a + b) = ofNatM M a +ₘ ofNatM M b := by
  induction b with
  | zero => simp [ofNatM, M.add_zero]
  | succ b ih =>
      simp [ofNatM, ih, M.add_assoc]

theorem ofNatM_mul (a b : Nat) : ofNatM M (a * b) = ofNatM M a *ₘ ofNatM M b := by
  induction b with
  | zero => simp [ofNatM, mul_zeroM M]
  | succ b ih =>
      simp [ofNatM, Nat.mul_succ, ofNatM_add M, ih, M.mul_add, M.mul_one]

theorem ofNatM_pos {n : Nat} (hn : 0 < n) : Zₘ <ₘ ofNatM M n := by
  induction n with
  | zero => cases hn
  | succ n ih =>
      cases n with
      | zero => simpa [ofNatM, zero_addM M] using zero_lt_oneM M
      | succ k =>
          have hk := ih (Nat.succ_pos k)
          have h1 : (Zₘ +ₘ Zₘ) <ₘ (ofNatM M (k + 1) +ₘ Iₘ) := by
            have ha := add_lt_add_rightM M hk (c := Zₘ)
            have hb := M.add_lt_add_left (ofNatM M (k + 1)) Zₘ Iₘ (zero_lt_oneM M)
            rw [M.add_zero] at hb
            exact M.lt_trans _ _ _ (by simpa [M.add_zero] using ha) hb
          simpa [ofNatM, M.add_zero] using h1

theorem ofNatM_ne_zero {n : Nat} (hn : 0 < n) : ofNatM M n ≠ Zₘ :=
  ne_zero_of_posM M (ofNatM_pos M hn)

theorem ofNatM_lt_ofNatM {a b : Nat} (h : a < b) : ofNatM M a <ₘ ofNatM M b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 := M.add_lt_add_left (ofNatM M a) Zₘ (ofNatM M (k + 1)) (ofNatM_pos M (Nat.succ_pos k))
  rw [M.add_zero, ← ofNatM_add M] at h1
  simpa [Nat.add_assoc] using h1

theorem ofFracM_lt_ofFracM {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : p₁ * q₂ < p₂ * q₁) : ofFracM M p₁ q₁ <ₘ ofFracM M p₂ q₂ := by
  have h1 : ofNatM M (p₁ * q₂) <ₘ ofNatM M (p₂ * q₁) := ofNatM_lt_ofNatM M h
  rw [ofNatM_mul M, ofNatM_mul M] at h1
  have hinv := mul_posM M (inv_posM M (ofNatM_pos M hq₁)) (inv_posM M (ofNatM_pos M hq₂))
  have h2 := mul_lt_mul_of_pos_rightM M hinv h1
  have hl : ((ofNatM M p₁ *ₘ ofNatM M q₂) *ₘ (M.inv (ofNatM M q₁) *ₘ M.inv (ofNatM M q₂))) =
      ofFracM M p₁ q₁ := by
    dsimp [ofFracM, divM]
    rw [M.mul_assoc, M.mul_comm (ofNatM M q₂), M.mul_assoc,
        inv_mulM M (ofNatM_ne_zero M hq₂), M.mul_one]
  have hr : ((ofNatM M p₂ *ₘ ofNatM M q₁) *ₘ (M.inv (ofNatM M q₁) *ₘ M.inv (ofNatM M q₂))) =
      ofFracM M p₂ q₂ := by
    dsimp [ofFracM, divM]
    rw [M.mul_assoc, ← M.mul_assoc (ofNatM M q₁),
        M.mul_inv _ (ofNatM_ne_zero M hq₁), one_mulM M]
  rwa [hl, hr] at h2

theorem ofFracM_add {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ofFracM M p₁ q₁ +ₘ ofFracM M p₂ q₂ = ofFracM M (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) := by
  have hne1 := ofNatM_ne_zero M hq₁
  have hne2 := ofNatM_ne_zero M hq₂
  have hne12 := ofNatM_ne_zero M (Nat.mul_pos hq₁ hq₂)
  -- multiply both sides by (q1 * q2)
  have eq_mul : (ofFracM M p₁ q₁ +ₘ ofFracM M p₂ q₂) *ₘ ofNatM M (q₁ * q₂) =
      ofFracM M (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) *ₘ ofNatM M (q₁ * q₂) := by
    rw [add_mulM M, ofNatM_mul M]
    have h1 : ofFracM M p₁ q₁ *ₘ (ofNatM M q₁ *ₘ ofNatM M q₂) = ofNatM M (p₁ * q₂) := by
      dsimp [ofFracM, divM]
      rw [← M.mul_assoc, M.mul_assoc (ofNatM M p₁), inv_mulM M hne1, M.mul_one, ofNatM_mul M]
    have h2 : ofFracM M p₂ q₂ *ₘ (ofNatM M q₁ *ₘ ofNatM M q₂) = ofNatM M (p₂ * q₁) := by
      dsimp [ofFracM, divM]
      rw [M.mul_comm (ofNatM M q₁), ← M.mul_assoc, M.mul_assoc (ofNatM M p₂),
          inv_mulM M hne2, M.mul_one, ofNatM_mul M]
    have h3 : ofFracM M (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) *ₘ (ofNatM M q₁ *ₘ ofNatM M q₂) =
        ofNatM M (p₁ * q₂ + p₂ * q₁) := by
      dsimp [ofFracM, divM]
      rw [← ofNatM_mul M, M.mul_assoc, inv_mulM M hne12, M.mul_one]
    rw [h1, h2, h3, ofNatM_add M]
  have := congrArg (fun x => x *ₘ M.inv (ofNatM M (q₁ * q₂))) eq_mul
  simpa [M.mul_assoc, M.mul_inv _ hne12, M.mul_one] using this

theorem ofFracM_mul {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ofFracM M p₁ q₁ *ₘ ofFracM M p₂ q₂ = ofFracM M (p₁ * p₂) (q₁ * q₂) := by
  have hne1 := ofNatM_ne_zero M hq₁
  have hne2 := ofNatM_ne_zero M hq₂
  have hne12 := ofNatM_ne_zero M (Nat.mul_pos hq₁ hq₂)
  have eq_mul : (ofFracM M p₁ q₁ *ₘ ofFracM M p₂ q₂) *ₘ ofNatM M (q₁ * q₂) =
      ofFracM M (p₁ * p₂) (q₁ * q₂) *ₘ ofNatM M (q₁ * q₂) := by
    rw [ofNatM_mul M]
    have h3 : ofFracM M (p₁ * p₂) (q₁ * q₂) *ₘ (ofNatM M q₁ *ₘ ofNatM M q₂) =
        ofNatM M (p₁ * p₂) := by
      dsimp [ofFracM, divM]
      rw [← ofNatM_mul M, M.mul_assoc, inv_mulM M hne12, M.mul_one]
    rw [h3]
    dsimp [ofFracM, divM]
    rw [M.mul_assoc (ofNatM M p₁ *ₘ M.inv (ofNatM M q₁)),
        M.mul_assoc (ofNatM M p₂),
        M.mul_comm (ofNatM M q₁) (ofNatM M q₂),
        ← M.mul_assoc (M.inv (ofNatM M q₂)),
        inv_mulM M hne2, one_mulM M,
        M.mul_assoc (ofNatM M p₁),
        M.mul_comm (M.inv (ofNatM M q₁)),
        M.mul_assoc (ofNatM M p₂),
        M.mul_inv _ hne1, M.mul_one, ofNatM_mul M]
  have := congrArg (fun x => x *ₘ M.inv (ofNatM M (q₁ * q₂))) eq_mul
  simpa [M.mul_assoc, M.mul_inv _ hne12, M.mul_one] using this

theorem ofFracM_one (p : Nat) : ofFracM M p 1 = ofNatM M p := by
  dsimp [ofFracM, divM]
  have h1 : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
  rw [h1]
  have hinv : M.inv Iₘ = Iₘ := by
    have := M.mul_inv Iₘ (M.zero_ne_one.symm)
    rwa [one_mulM M] at this
  rw [hinv, M.mul_one]

/-! ### Elementary exp / ln laws and zero-calculus monotonicity of w(k) -/

theorem ln_oneM : M.ln Iₘ = Zₘ := by
  rw [← M.exp_zero, M.ln_exp]

theorem ln_mulM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) :
    M.ln (a *ₘ b) = M.ln a +ₘ M.ln b := by
  have h : M.exp (M.ln a +ₘ M.ln b) = a *ₘ b := by
    rw [M.exp_add, M.exp_ln a ha, M.exp_ln b hb]
  rw [← h, M.ln_exp]

theorem ln_invM {a : α} (ha : Zₘ <ₘ a) : M.ln (M.inv a) = M.neg (M.ln a) := by
  have h := ln_mulM M ha (inv_posM M ha)
  rw [M.mul_inv a (ne_zero_of_posM M ha), ln_oneM M] at h
  have h2 := congrArg (fun x => M.add (M.neg (M.ln a)) x) h
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using h2.symm

theorem ln_divM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) :
    M.ln (divM M a b) = subM M (M.ln a) (M.ln b) := by
  dsimp [divM, subM]
  rw [ln_mulM M ha (inv_posM M hb), ln_invM M hb]

theorem ln_pow_natM {a : α} (ha : Zₘ <ₘ a) (n : Nat) :
    M.ln (Nat.rec Iₘ (fun _ acc => acc *ₘ a) n) = ofNatM M n *ₘ M.ln a := by
  induction n with
  | zero =>
      change M.ln Iₘ = ofNatM M 0 *ₘ M.ln a
      simp [ofNatM, ln_oneM M, zero_mulM M]
  | succ n ih =>
      have hpow_pos : Zₘ <ₘ Nat.rec Iₘ (fun _ acc => acc *ₘ a) n := by
        clear ih
        induction n with
        | zero => exact zero_lt_oneM M
        | succ k ihk => exact mul_posM M ihk ha
      change M.ln (Nat.rec Iₘ (fun _ acc => acc *ₘ a) n *ₘ a) =
             (ofNatM M n +ₘ Iₘ) *ₘ M.ln a
      rw [ln_mulM M hpow_pos ha, ih, add_mulM M, one_mulM M]

theorem exp_strictMonoM {a b : α} (h : a <ₘ b) : M.exp a <ₘ M.exp b := by
  have hd : Zₘ <ₘ subM M b a := sub_pos_of_ltM M h
  have hne : subM M b a ≠ Zₘ := ne_zero_of_posM M hd
  have h1 : (Iₘ +ₘ subM M b a) <ₘ M.exp (subM M b a) := M.one_add_lt_exp _ hne
  have hgt1 : Iₘ <ₘ M.exp (subM M b a) := by
    have ha := M.add_lt_add_left Iₘ Zₘ (subM M b a) hd
    rw [M.add_zero] at ha
    exact M.lt_trans _ _ _ ha h1
  have hm := M.mul_lt_mul_of_pos_left (M.exp a) Iₘ (M.exp (subM M b a)) (M.exp_pos a) hgt1
  rw [M.mul_one, ← M.exp_add] at hm
  have heq : (a +ₘ subM M b a) = b := by
    dsimp [subM]
    rw [M.add_comm b (M.neg a), ← M.add_assoc, M.add_neg, zero_addM M]
  rwa [heq] at hm

theorem ln_strictMonoM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) (h : a <ₘ b) :
    M.ln a <ₘ M.ln b := by
  rcases M.le_total (M.ln a) (M.ln b) with hle | hle
  · rcases M.lt_or_eq_of_le _ _ hle with hlt | heq
    · exact hlt
    · have := congrArg M.exp heq
      rw [M.exp_ln a ha, M.exp_ln b hb] at this
      subst this
      exact False.elim (M.lt_irrefl _ h)
  · rcases M.lt_or_eq_of_le _ _ hle with hlt | heq
    · have := exp_strictMonoM M hlt
      rw [M.exp_ln b hb, M.exp_ln a ha] at this
      exact False.elim (M.lt_irrefl _ (M.lt_trans _ _ _ h this))
    · have := congrArg M.exp heq
      rw [M.exp_ln b hb, M.exp_ln a ha] at this
      subst this
      exact False.elim (M.lt_irrefl _ h)

theorem ln_le_of_leM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) (h : a ≤ₘ b) :
    M.ln a ≤ₘ M.ln b := by
  rcases M.lt_or_eq_of_le _ _ h with hlt | heq
  · exact M.le_of_lt _ _ (ln_strictMonoM M ha hb hlt)
  · subst heq; exact M.le_refl _

/-- Fundamental inequality: `ln t < t - 1` for `t > 0, t != 1`. -/
theorem ln_lt_sub_oneM {t : α} (ht : Zₘ <ₘ t) (hne : t ≠ Iₘ) :
    M.ln t <ₘ subM M t Iₘ := by
  have hlne : M.ln t ≠ Zₘ := by
    intro h0
    have := congrArg M.exp h0
    rw [M.exp_ln t ht, M.exp_zero] at this
    exact hne this
  have h1 : (Iₘ +ₘ M.ln t) <ₘ M.exp (M.ln t) := M.one_add_lt_exp (M.ln t) hlne
  rw [M.exp_ln t ht] at h1
  have h2 := add_lt_add_rightM M h1 (c := M.neg Iₘ)
  have hl : ((Iₘ +ₘ M.ln t) +ₘ M.neg Iₘ) = M.ln t := by
    rw [M.add_comm Iₘ, M.add_assoc, M.add_neg, M.add_zero]
  simpa [subM, hl] using h2

/-- Zero-calculus proof: `f(u) = ln u / u` is strictly decreasing on `[e, inf)`. -/
theorem ln_div_self_strictDec {u v : α} (he : M.exp Iₘ ≤ₘ u) (huv : u <ₘ v) :
    divM M (M.ln v) v <ₘ divM M (M.ln u) u := by
  have hu : Zₘ <ₘ u := M.lt_of_lt_of_le _ _ _ (M.exp_pos Iₘ) he
  have hv : Zₘ <ₘ v := M.lt_trans _ _ _ hu huv
  have hlnu_ge1 : Iₘ ≤ₘ M.ln u := by
    have := ln_le_of_leM M (M.exp_pos Iₘ) hu he
    rwa [M.ln_exp] at this
  let t := divM M v u
  have ht_pos : Zₘ <ₘ t := div_posM M hv hu
  have ht_gt1 : Iₘ <ₘ t := by
    have := mul_lt_mul_of_pos_rightM M (inv_posM M hu) huv
    rwa [M.mul_inv u (ne_zero_of_posM M hu)] at this
  have ht_ne1 : t ≠ Iₘ := fun h => M.lt_irrefl _ (h ▸ ht_gt1)
  have hstep1 : M.ln t <ₘ subM M t Iₘ := ln_lt_sub_oneM M ht_pos ht_ne1
  have hsub_pos : Zₘ ≤ₘ subM M t Iₘ := M.le_of_lt _ _ (sub_pos_of_ltM M ht_gt1)
  have hstep2 : subM M t Iₘ ≤ₘ (subM M t Iₘ *ₘ M.ln u) := by
    have := M.mul_le_mul_of_nonneg_left (subM M t Iₘ) Iₘ (M.ln u) hsub_pos hlnu_ge1
    rwa [M.mul_one] at this
  have hlnt : M.ln t <ₘ (subM M t Iₘ *ₘ M.ln u) := M.lt_of_lt_of_le _ _ _ hstep1 hstep2
  -- Multiply by u > 0: u * ln t < (v - u) * ln u
  have hmul := M.mul_lt_mul_of_pos_left u _ _ hu hlnt
  have htu : (u *ₘ subM M t Iₘ) = subM M v u := by
    dsimp [subM, t, divM]
    rw [M.mul_add]
    have h1 : (u *ₘ (v *ₘ M.inv u)) = v := by
      rw [M.mul_comm v (M.inv u), ← M.mul_assoc, M.mul_inv u (ne_zero_of_posM M hu), one_mulM M]
    have h2 : (u *ₘ M.neg Iₘ) = M.neg u := by
      have e : (u *ₘ Iₘ) +ₘ (u *ₘ M.neg Iₘ) = Zₘ := by
        rw [← M.mul_add, M.add_neg, mul_zeroM M]
      rw [M.mul_one] at e
      have e2 := congrArg (fun x => M.add (M.neg u) x) e
      simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2
    rw [h1, h2]
  have hrhs : (u *ₘ (subM M t Iₘ *ₘ M.ln u)) = subM M (v *ₘ M.ln u) (u *ₘ M.ln u) := by
    rw [← M.mul_assoc, htu]
    dsimp [subM]
    rw [add_mulM M]
    congr 1
    have e : (u *ₘ M.ln u) +ₘ (M.neg u *ₘ M.ln u) = Zₘ := by
      rw [← add_mulM M, M.add_neg, zero_mulM M]
    have e2 := congrArg (fun x => M.add (M.neg (u *ₘ M.ln u)) x) e
    simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2
  have hln_v : M.ln v = M.ln u +ₘ M.ln t := by
    have heq : v = u *ₘ t := by
      dsimp [t, divM]
      rw [M.mul_comm v (M.inv u), ← M.mul_assoc, M.mul_inv u (ne_zero_of_posM M hu), one_mulM M]
    rw [heq, ln_mulM M hu ht_pos]
  rw [hrhs] at hmul
  -- Add u * ln u to both sides: u * ln v < v * ln u
  have hadd := M.add_lt_add_left (u *ₘ M.ln u) _ _ hmul
  have hlhs_eq : ((u *ₘ M.ln u) +ₘ (u *ₘ M.ln t)) = (u *ₘ M.ln v) := by
    rw [← M.mul_add, ← hln_v]
  have hrhs_eq : ((u *ₘ M.ln u) +ₘ subM M (v *ₘ M.ln u) (u *ₘ M.ln u)) = (v *ₘ M.ln u) := by
    dsimp [subM]
    rw [M.add_comm (v *ₘ M.ln u), ← M.add_assoc, M.add_neg, zero_addM M]
  rw [hlhs_eq, hrhs_eq] at hadd
  -- Divide by u * v > 0
  have hinv := mul_posM M (inv_posM M hu) (inv_posM M hv)
  have hdiv := mul_lt_mul_of_pos_rightM M hinv hadd
  have hdl : ((u *ₘ M.ln v) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln v) v := by
    dsimp [divM]
    rw [M.mul_assoc u (M.ln v),
        M.mul_comm (M.ln v) (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u),
        M.mul_inv u (ne_zero_of_posM M hu), one_mulM M, M.mul_comm]
  have hdr : ((v *ₘ M.ln u) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln u) u := by
    dsimp [divM]
    rw [M.mul_comm (M.inv u) (M.inv v),
        M.mul_assoc v (M.ln u),
        M.mul_comm (M.ln u) (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v),
        M.mul_inv v (ne_zero_of_posM M hv), one_mulM M, M.mul_comm]
  rwa [hdl, hdr] at hdiv

/-- Zero-calculus proof: `f(u) = ln u / u` is strictly increasing on `(0, e]`. -/
theorem ln_div_self_strictInc {u v : α} (hu : Zₘ <ₘ u) (huv : u <ₘ v) (hve : v ≤ₘ M.exp Iₘ) :
    divM M (M.ln u) u <ₘ divM M (M.ln v) v := by
  have hv : Zₘ <ₘ v := M.lt_trans _ _ _ hu huv
  have hlnv_le1 : M.ln v ≤ₘ Iₘ := by
    have := ln_le_of_leM M hv (M.exp_pos Iₘ) hve
    rwa [M.ln_exp] at this
  let s := divM M u v
  have hs_pos : Zₘ <ₘ s := div_posM M hu hv
  have hs_lt1 : s <ₘ Iₘ := by
    have := mul_lt_mul_of_pos_rightM M (inv_posM M hv) huv
    rwa [M.mul_inv v (ne_zero_of_posM M hv)] at this
  have hs_ne1 : s ≠ Iₘ := fun h => M.lt_irrefl _ (h ▸ hs_lt1)
  have hstep1 : M.ln s <ₘ subM M s Iₘ := ln_lt_sub_oneM M hs_pos hs_ne1
  -- equivalently 1 - s < -ln s = ln(v/u)
  have h1s_pos : Zₘ ≤ₘ subM M Iₘ s := M.le_of_lt _ _ (sub_pos_of_ltM M hs_lt1)
  have hstep2 : (subM M Iₘ s *ₘ M.ln v) ≤ₘ subM M Iₘ s := by
    have := M.mul_le_mul_of_nonneg_left (subM M Iₘ s) (M.ln v) Iₘ h1s_pos hlnv_le1
    rwa [M.mul_one] at this
  have hneg_lt : subM M Iₘ s <ₘ M.neg (M.ln s) := by
    have h1 := M.add_lt_add_left (M.neg (M.ln s)) _ _ hstep1
    rw [neg_addM M] at h1
    have h2 := add_lt_add_rightM M h1 (c := M.neg (subM M s Iₘ))
    rw [M.add_assoc, M.add_neg, M.add_zero, zero_addM M] at h2
    have hneg_sub : M.neg (subM M s Iₘ) = subM M Iₘ s := by
      have e : subM M s Iₘ +ₘ subM M Iₘ s = Zₘ := by
        dsimp [subM]
        rw [M.add_assoc s, ← M.add_assoc (M.neg Iₘ), neg_addM M, zero_addM M, M.add_neg]
      have e2 := congrArg (fun x => M.add (M.neg (subM M s Iₘ)) x) e
      simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2.symm
    rwa [hneg_sub] at h2
  have hcmp : (subM M Iₘ s *ₘ M.ln v) <ₘ M.neg (M.ln s) :=
    M.lt_of_le_of_lt _ _ _ hstep2 hneg_lt
  -- Multiply by v > 0 and rearrange to v * ln u < u * ln v
  have hmul := M.mul_lt_mul_of_pos_left v _ _ hv hcmp
  have h_inv_v := inv_posM M hv
  have h_inv_u := inv_posM M hu
  have hln_u : M.ln u = M.ln v +ₘ M.ln s := by
    have heq : u = v *ₘ s := by
      dsimp [s, divM]
      rw [M.mul_comm u (M.inv v), ← M.mul_assoc, M.mul_inv v (ne_zero_of_posM M hv), one_mulM M]
    rw [heq, ln_mulM M hv hs_pos]
  -- Finish via same algebraic rearrangement
  have hneg_mul_r : ∀ x y, (x *ₘ M.neg y) = M.neg (x *ₘ y) := fun x y => by
    have e : (x *ₘ y) +ₘ (x *ₘ M.neg y) = Zₘ := by
      rw [← M.mul_add, M.add_neg, mul_zeroM M]
    have e2 := congrArg (fun z => M.add (M.neg (x *ₘ y)) z) e
    simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2
  have hneg_mul_l : ∀ x y, (M.neg x *ₘ y) = M.neg (x *ₘ y) := fun x y => by
    rw [M.mul_comm, hneg_mul_r, M.mul_comm]
  have hsv : (v *ₘ subM M Iₘ s) = subM M v u := by
    dsimp [subM, s, divM]
    rw [M.mul_add, M.mul_one, hneg_mul_r]
    congr 2
    rw [M.mul_comm u (M.inv v), ← M.mul_assoc, M.mul_inv v (ne_zero_of_posM M hv), one_mulM M]
  rw [← M.mul_assoc, hsv, hneg_mul_r] at hmul
  -- (v - u) * ln v < - (v * ln s)  =>  v * (ln v + ln s) < u * ln v
  have hsub_d : (subM M v u *ₘ M.ln v) = subM M (v *ₘ M.ln v) (u *ₘ M.ln v) := by
    dsimp [subM]
    rw [add_mulM M, hneg_mul_l]
  rw [hsub_d] at hmul
  have h1 := M.add_lt_add_left (v *ₘ M.ln s) _ _ hmul
  rw [M.add_neg] at h1
  have h2 := add_lt_add_rightM M h1 (c := u *ₘ M.ln v)
  rw [zero_addM M] at h2
  have hsimp : ((v *ₘ M.ln s) +ₘ subM M (v *ₘ M.ln v) (u *ₘ M.ln v)) +ₘ (u *ₘ M.ln v) =
      v *ₘ M.ln u := by
    dsimp [subM]
    rw [M.add_assoc (v *ₘ M.ln s), M.add_assoc (v *ₘ M.ln v), neg_addM M, M.add_zero,
        M.add_comm (v *ₘ M.ln s), ← M.mul_add, ← hln_u]
  rw [hsimp] at h2
  -- Divide both sides by u * v > 0
  have hdiv := mul_lt_mul_of_pos_rightM M (mul_posM M h_inv_u h_inv_v) h2
  have cancel_l : ((v *ₘ M.ln u) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln u) u := by
    dsimp [divM]
    rw [M.mul_comm (M.inv u) (M.inv v), M.mul_assoc v (M.ln u),
        M.mul_comm (M.ln u) (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v),
        M.mul_inv v (ne_zero_of_posM M hv), one_mulM M, M.mul_comm]
  have cancel_r : ((u *ₘ M.ln v) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln v) v := by
    dsimp [divM]
    rw [M.mul_assoc u (M.ln v),
        M.mul_comm (M.ln v) (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u),
        M.mul_inv u (ne_zero_of_posM M hu), one_mulM M, M.mul_comm]
  rwa [cancel_l, cancel_r] at hdiv

/-- `w(k) = ln(ln k) / ln k` is strictly decreasing on `[e^e, +infinity)`. -/
theorem w_strictDec_on {a b : α} (hea : M.exp (M.exp Iₘ) ≤ₘ a) (hab : a <ₘ b) :
    wM M b <ₘ wM M a := by
  have ha : Zₘ <ₘ a := M.lt_of_lt_of_le _ _ _ (M.exp_pos _) hea
  have hb : Zₘ <ₘ b := M.lt_trans _ _ _ ha hab
  have hu : M.exp Iₘ ≤ₘ M.ln a := by
    have := ln_le_of_leM M (M.exp_pos _) ha hea
    rwa [M.ln_exp] at this
  have huv : M.ln a <ₘ M.ln b := ln_strictMonoM M ha hb hab
  exact ln_div_self_strictDec M hu huv

/-- `w(k) = ln(ln k) / ln k` is strictly increasing on `(1, e^e]`. -/
theorem w_strictInc_on {a b : α} (ha1 : Iₘ <ₘ a) (hab : a <ₘ b)
    (hbe : b ≤ₘ M.exp (M.exp Iₘ)) : wM M a <ₘ wM M b := by
  have ha : Zₘ <ₘ a := M.lt_trans _ _ _ (zero_lt_oneM M) ha1
  have hb : Zₘ <ₘ b := M.lt_trans _ _ _ ha hab
  have hu : Zₘ <ₘ M.ln a := by
    have := ln_strictMonoM M (zero_lt_oneM M) ha ha1
    rwa [ln_oneM M] at this
  have huv : M.ln a <ₘ M.ln b := ln_strictMonoM M ha hb hab
  have hve : M.ln b ≤ₘ M.exp Iₘ := by
    have := ln_le_of_leM M hb (M.exp_pos _) hbe
    rwa [M.ln_exp] at this
  exact ln_div_self_strictInc M hu huv hve

end Core

/-! ### Certified exact-rational bounds and uniform theorems -/

section Bounds

variable {α : Type} (M : LogExpModel α)

local infixl:65 " +ₘ " => M.add
local infixl:70 " *ₘ " => M.mul
local infix:50 " <ₘ " => M.lt
local infix:50 " ≤ₘ " => M.le
local notation "Zₘ" => M.zero
local notation "Iₘ" => M.one

def powM (a : α) : Nat → α
  | 0 => M.one
  | n + 1 => powM a n *ₘ a

theorem powM_eq_ofNat (b n : Nat) : powM M (ofNatM M b) n = ofNatM M (b ^ n) := by
  induction n with
  | zero => simp [powM, ofNatM, zero_addM M]
  | succ n ih =>
      simp [powM, Nat.pow_succ, ih, ofNatM_mul M]

theorem ln_powM_eq (a : α) (ha : Zₘ <ₘ a) (n : Nat) :
    M.ln (powM M a n) = ofNatM M n *ₘ M.ln a := by
  induction n with
  | zero => simp [powM, ofNatM, ln_oneM M, zero_mulM M]
  | succ n ih =>
      have hpos : Zₘ <ₘ powM M a n := by
        clear ih
        induction n with
        | zero => exact zero_lt_oneM M
        | succ k ihk => exact mul_posM M ihk ha
      simp only [powM, ofNatM, ln_mulM M hpos ha, ih, add_mulM M, one_mulM M]

theorem ln_pow_ofNat (b n : Nat) (hb : 0 < b) :
    M.ln (ofNatM M (b ^ n)) = ofNatM M n *ₘ M.ln (ofNatM M b) := by
  rw [← powM_eq_ofNat M, ln_powM_eq M _ (ofNatM_pos M hb)]

theorem ofFracM_pos {p q : Nat} (hp : 0 < p) (hq : 0 < q) : Zₘ <ₘ ofFracM M p q :=
  div_posM M (ofNatM_pos M hp) (ofNatM_pos M hq)

theorem ofFracM_le_ofFracM {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : p₁ * q₂ ≤ p₂ * q₁) : ofFracM M p₁ q₁ ≤ₘ ofFracM M p₂ q₂ := by
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · exact M.le_of_lt _ _ (ofFracM_lt_ofFracM M hq₁ hq₂ hlt)
  · have h1 : ofNatM M (p₁ * q₂) = ofNatM M (p₂ * q₁) := congrArg (ofNatM M) heq
    rw [ofNatM_mul M, ofNatM_mul M] at h1
    have hmul := congrArg (fun x => x *ₘ (M.inv (ofNatM M q₁) *ₘ M.inv (ofNatM M q₂))) h1
    have hl : ((ofNatM M p₁ *ₘ ofNatM M q₂) *ₘ (M.inv (ofNatM M q₁) *ₘ M.inv (ofNatM M q₂))) =
        ofFracM M p₁ q₁ := by
      dsimp [ofFracM, divM]
      rw [M.mul_assoc, M.mul_comm (ofNatM M q₂), M.mul_assoc,
          inv_mulM M (ofNatM_ne_zero M hq₂), M.mul_one]
    have hr : ((ofNatM M p₂ *ₘ ofNatM M q₁) *ₘ (M.inv (ofNatM M q₁) *ₘ M.inv (ofNatM M q₂))) =
        ofFracM M p₂ q₂ := by
      dsimp [ofFracM, divM]
      rw [M.mul_assoc, ← M.mul_assoc (ofNatM M q₁),
          M.mul_inv _ (ofNatM_ne_zero M hq₁), one_mulM M]
    rw [hl, hr] at hmul
    rw [hmul]
    exact M.le_refl _

theorem ofFracM_sub {p₁ q₁ p₂ q₂ : Nat} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hle : p₂ * q₁ ≤ p₁ * q₂) :
    subM M (ofFracM M p₁ q₁) (ofFracM M p₂ q₂) = ofFracM M (p₁ * q₂ - p₂ * q₁) (q₁ * q₂) := by
  have hsum : ofFracM M (p₁ * q₂ - p₂ * q₁) (q₁ * q₂) +ₘ ofFracM M p₂ q₂ = ofFracM M p₁ q₁ := by
    rw [ofFracM_add M (Nat.mul_pos hq₁ hq₂) hq₂]
    have hnum : (p₁ * q₂ - p₂ * q₁) * q₂ + p₂ * (q₁ * q₂) = p₁ * (q₂ * q₂) := by
      have h1 : p₂ * (q₁ * q₂) = (p₂ * q₁) * q₂ := by rw [Nat.mul_assoc]
      rw [h1, ← Nat.add_mul, Nat.sub_add_cancel hle, Nat.mul_assoc]
    have hden : q₁ * q₂ * q₂ = q₁ * (q₂ * q₂) := by rw [Nat.mul_assoc]
    rw [hnum, hden]
    have h1 := ofFracM_le_ofFracM M (p₁ := p₁ * (q₂ * q₂)) (q₁ := q₁ * (q₂ * q₂))
      (p₂ := p₁) (q₂ := q₁) (Nat.mul_pos hq₁ (Nat.mul_pos hq₂ hq₂)) hq₁
      (by rw [Nat.mul_assoc, Nat.mul_comm (q₂ * q₂), ← Nat.mul_assoc]; exact Nat.le_refl _)
    have h2 := ofFracM_le_ofFracM M (p₁ := p₁) (q₁ := q₁)
      (p₂ := p₁ * (q₂ * q₂)) (q₂ := q₁ * (q₂ * q₂)) hq₁ (Nat.mul_pos hq₁ (Nat.mul_pos hq₂ hq₂))
      (by rw [Nat.mul_assoc, Nat.mul_comm (q₂ * q₂), ← Nat.mul_assoc]; exact Nat.le_refl _)
    exact M.le_antisymm _ _ h1 h2
  have h2 := congrArg (fun x => M.add x (M.neg (ofFracM M p₂ q₂))) hsum
  dsimp [subM]
  simpa [M.add_assoc, M.add_neg, M.add_zero] using h2.symm

theorem ofFracM_div {p₁ q₁ p₂ q₂ : Nat} (hp₂ : 0 < p₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    divM M (ofFracM M p₁ q₁) (ofFracM M p₂ q₂) = ofFracM M (p₁ * q₂) (q₁ * p₂) := by
  have hinv_eq : M.inv (ofFracM M p₂ q₂) = ofFracM M q₂ p₂ := by
    have hmul : ofFracM M p₂ q₂ *ₘ ofFracM M q₂ p₂ = Iₘ := by
      rw [ofFracM_mul M hq₂ hp₂, Nat.mul_comm q₂ p₂]
      dsimp [ofFracM, divM]
      exact M.mul_inv _ (ofNatM_ne_zero M (Nat.mul_pos hp₂ hq₂))
    have hne := ne_zero_of_posM M (ofFracM_pos M hp₂ hq₂)
    have e := congrArg (fun x => M.mul (M.inv (ofFracM M p₂ q₂)) x) hmul
    rw [← M.mul_assoc, inv_mulM M hne, one_mulM M, M.mul_one] at e
    exact e.symm
  dsimp [divM]
  rw [hinv_eq, ofFracM_mul M hq₁ hp₂]

theorem ofNatM_mul_ofFracM (n p q : Nat) (hq : 0 < q) :
    ofNatM M n *ₘ ofFracM M p q = ofFracM M (n * p) q := by
  rw [← ofFracM_one M n, ofFracM_mul M Nat.one_pos hq, Nat.one_mul]

theorem ofNatM_div_eq_ofFracM (p q : Nat) : divM M (ofNatM M p) (ofNatM M q) = ofFracM M p q := rfl

theorem ln_ratio_gt {p q N a b : Nat} (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hb : 0 < b)
    (hcmp : a * (atanhLoQ p q N (Nat.add_pos_left hp q)).den <
            (atanhLoQ p q N (Nat.add_pos_left hp q)).num * b) :
    ofFracM M a b <ₘ M.ln (ofFracM M p q) := by
  have hlo := M.atanh_lower p q N hp hq hqp (ofNatM M) rfl (fun _ => rfl)
  let lo := atanhLoQ p q N (Nat.add_pos_left hp q)
  have hlt : ofFracM M a b <ₘ ofFracM M lo.num lo.den :=
    ofFracM_lt_ofFracM M hb lo.hden hcmp
  exact M.lt_of_lt_of_le _ _ _ hlt hlo

theorem ln_ratio_lt {p q N a b : Nat} (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hb : 0 < b)
    (hcmp : (atanhHiQ p q N hp hq).num * b < a * (atanhHiQ p q N hp hq).den) :
    M.ln (ofFracM M p q) <ₘ ofFracM M a b := by
  have hhi := M.atanh_upper p q N hp hq hqp (ofNatM M) rfl (fun _ => rfl)
  let hi := atanhHiQ p q N hp hq
  have hlt : ofFracM M hi.num hi.den <ₘ ofFracM M a b :=
    ofFracM_lt_ofFracM M hi.hden hb hcmp
  exact M.lt_of_le_of_lt _ _ _ hhi hlt

theorem ln_mul_ofNat_lt {a b p q c d : Nat} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hd : 0 < d)
    (h1 : ofFracM M p q <ₘ M.ln (ofNatM M a))
    (h2 : ofFracM M c d <ₘ M.ln (ofNatM M b)) :
    ofFracM M (p * d + c * q) (q * d) <ₘ M.ln (ofNatM M (a * b)) := by
  rw [ofNatM_mul M, ln_mulM M (ofNatM_pos M ha) (ofNatM_pos M hb), ← ofFracM_add M hq hd]
  exact M.lt_trans _ _ _
    (add_lt_add_rightM M h1)
    (M.add_lt_add_left _ _ _ h2)

theorem ln_mul_ofNat_gt {a b p q c d : Nat} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hd : 0 < d)
    (h1 : M.ln (ofNatM M a) <ₘ ofFracM M p q)
    (h2 : M.ln (ofNatM M b) <ₘ ofFracM M c d) :
    M.ln (ofNatM M (a * b)) <ₘ ofFracM M (p * d + c * q) (q * d) := by
  rw [ofNatM_mul M, ln_mulM M (ofNatM_pos M ha) (ofNatM_pos M hb), ← ofFracM_add M hq hd]
  exact M.lt_trans _ _ _
    (add_lt_add_rightM M h1)
    (M.add_lt_add_left _ _ _ h2)

theorem add_lt_add_M {a b c d : α} (h1 : a <ₘ b) (h2 : c <ₘ d) : (a +ₘ c) <ₘ (b +ₘ d) :=
  M.lt_trans _ _ _ (add_lt_add_rightM M h1) (M.add_lt_add_left _ _ _ h2)

theorem sub_lt_sub_M {a b c d : α} (h1 : a <ₘ b) (h2 : c <ₘ d) : subM M a d <ₘ subM M b c := by
  dsimp [subM]
  have hneg : M.neg d <ₘ M.neg c := by
    have h := M.add_lt_add_left (M.neg c) c d h2
    rw [neg_addM M] at h
    have h' := add_lt_add_rightM M h (c := M.neg d)
    rw [zero_addM M, M.add_assoc, M.add_neg, M.add_zero] at h'
    exact h'
  exact add_lt_add_M M h1 hneg

theorem nat_mul_w_gt {k : Nat} {a b c d p q : Nat} {x : α}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q) (hc : 0 < c)
    (hx_gt : ofFracM M a b <ₘ M.ln (M.ln x))
    (hx_lt : M.ln x <ₘ ofFracM M c d)
    (hln_pos : Zₘ <ₘ M.ln x)
    (hcmp : p * (b * c) < k * a * (d * q)) :
    ofFracM M p q <ₘ ofNatM M k *ₘ wM M x := by
  have ha_pos : Zₘ <ₘ ofFracM M a b := by
    rcases Nat.eq_zero_or_pos a with rfl | hap
    · have : k * 0 * (d * q) = 0 := by simp
      rw [this] at hcmp
      cases hcmp
    · exact ofFracM_pos M hap hb
  have h1 : ofFracM M p q <ₘ ofFracM M (k * a * d) (b * c) :=
    ofFracM_lt_ofFracM M hq (Nat.mul_pos hb hc) (p₁ := p) (q₁ := q)
      (p₂ := k * a * d) (q₂ := b * c) (by
        rw [Nat.mul_assoc (k * a) d q]
        exact hcmp)
  have hinv : M.inv (ofFracM M c d) <ₘ M.inv (M.ln x) := by
    have hc_pos := ofFracM_pos M hc hd
    have hmul := M.mul_lt_mul_of_pos_left (M.inv (M.ln x) *ₘ M.inv (ofFracM M c d))
      _ _ (mul_posM M (inv_posM M hln_pos) (inv_posM M hc_pos)) hx_lt
    have hl : ((M.inv (M.ln x) *ₘ M.inv (ofFracM M c d)) *ₘ M.ln x) = M.inv (ofFracM M c d) := by
      rw [M.mul_comm (M.inv (M.ln x)), M.mul_assoc, inv_mulM M (ne_zero_of_posM M hln_pos), M.mul_one]
    have hr : ((M.inv (M.ln x) *ₘ M.inv (ofFracM M c d)) *ₘ ofFracM M c d) = M.inv (M.ln x) := by
      rw [M.mul_assoc, inv_mulM M (ne_zero_of_posM M hc_pos), M.mul_one]
    rwa [hl, hr] at hmul
  have hdiv_lt : divM M (ofFracM M a b) (ofFracM M c d) <ₘ wM M x := by
    dsimp [divM, wM]
    exact M.lt_trans _ _ _
      (M.mul_lt_mul_of_pos_left _ _ _ ha_pos hinv)
      (mul_lt_mul_of_pos_rightM M (inv_posM M hln_pos) hx_gt)
  have hfrac_eq : divM M (ofFracM M a b) (ofFracM M c d) = ofFracM M (a * d) (b * c) :=
    ofFracM_div M hc hb hd
  have hk_eq : ofNatM M k *ₘ ofFracM M (a * d) (b * c) = ofFracM M (k * a * d) (b * c) := by
    rw [← ofFracM_one M k, ofFracM_mul M Nat.one_pos (Nat.mul_pos hb hc), Nat.one_mul, Nat.mul_assoc]
  rw [hfrac_eq] at hdiv_lt
  have hk_pos : Zₘ <ₘ ofNatM M k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · simp at hcmp
    · exact ofNatM_pos M hkp
  have hkmul := M.mul_lt_mul_of_pos_left (ofNatM M k) _ _ hk_pos hdiv_lt
  rw [hk_eq] at hkmul
  exact M.lt_trans _ _ _ h1 hkmul

theorem w_lt_ofFrac {a b c d p q : Nat} {x : α}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q) (hc : 0 < c)
    (hx_lt : M.ln (M.ln x) <ₘ ofFracM M a b)
    (hx_gt : ofFracM M c d <ₘ M.ln x)
    (hcmp : a * d * q < p * (b * c)) :
    wM M x <ₘ ofFracM M p q := by
  have hc_pos := ofFracM_pos M hc hd
  have hln_pos : Zₘ <ₘ M.ln x := M.lt_trans _ _ _ hc_pos hx_gt
  have hinv : M.inv (M.ln x) <ₘ M.inv (ofFracM M c d) := by
    have hmul := M.mul_lt_mul_of_pos_left (M.inv (M.ln x) *ₘ M.inv (ofFracM M c d))
      _ _ (mul_posM M (inv_posM M hln_pos) (inv_posM M hc_pos)) hx_gt
    have hll : ((M.inv (M.ln x) *ₘ M.inv (ofFracM M c d)) *ₘ ofFracM M c d) = M.inv (M.ln x) := by
      rw [M.mul_assoc, inv_mulM M (ne_zero_of_posM M hc_pos), M.mul_one]
    have hr : ((M.inv (M.ln x) *ₘ M.inv (ofFracM M c d)) *ₘ M.ln x) = M.inv (ofFracM M c d) := by
      rw [M.mul_comm (M.inv (M.ln x)), M.mul_assoc, inv_mulM M (ne_zero_of_posM M hln_pos), M.mul_one]
    rwa [hll, hr] at hmul
  have ha_pos : Zₘ <ₘ ofFracM M a b := ofFracM_pos M ha hb
  have hdiv_lt : wM M x <ₘ divM M (ofFracM M a b) (ofFracM M c d) := by
    dsimp [divM, wM]
    exact M.lt_trans _ _ _
      (mul_lt_mul_of_pos_rightM M (inv_posM M hln_pos) hx_lt)
      (M.mul_lt_mul_of_pos_left _ _ _ ha_pos hinv)
  rw [ofFracM_div M hc hb hd] at hdiv_lt
  have hcmp_f := ofFracM_lt_ofFracM M (Nat.mul_pos hb hc) hq hcmp
  exact M.lt_trans _ _ _ hdiv_lt hcmp_f

/-! ### Certified constants: ln 2, ln 3, ln 4, w 3, w 4, 15 < e^e < 16 -/

theorem ln_3_2_lo : ofFracM M 4054651079 10000000000 <ₘ M.ln (ofFracM M 3 2) :=
  ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 5) (by decide)

theorem ln_3_2_hi : M.ln (ofFracM M 3 2) <ₘ ofFracM M 4054651082 10000000000 :=
  ln_ratio_lt M (by decide) (by decide) (by decide) (by decide) (N := 5) (by decide)

theorem ln_4_3_lo : ofFracM M 2876820723 10000000000 <ₘ M.ln (ofFracM M 4 3) :=
  ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 4) (by decide)

theorem ln_4_3_hi : M.ln (ofFracM M 4 3) <ₘ ofFracM M 2876820726 10000000000 :=
  ln_ratio_lt M (by decide) (by decide) (by decide) (by decide) (N := 4) (by decide)

theorem ln2_lo : ofFracM M 693147180 1000000000 <ₘ M.ln (ofNatM M 2) := by
  have heq : ofNatM M 2 = ofFracM M 3 2 *ₘ ofFracM M 4 3 := by
    rw [ofFracM_mul M (by decide) (by decide)]
    rw [← ofFracM_one M 2]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  rw [heq, ln_mulM M (ofFracM_pos M (by decide) (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have hs := add_lt_add_M M (ln_3_2_lo M) (ln_4_3_lo M)
  rw [ofFracM_add M (by decide) (by decide)] at hs
  exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs

theorem ln2_hi : M.ln (ofNatM M 2) <ₘ ofFracM M 693147181 1000000000 := by
  have heq : ofNatM M 2 = ofFracM M 3 2 *ₘ ofFracM M 4 3 := by
    rw [ofFracM_mul M (by decide) (by decide)]
    rw [← ofFracM_one M 2]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  rw [heq, ln_mulM M (ofFracM_pos M (by decide) (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have hs := add_lt_add_M M (ln_3_2_hi M) (ln_4_3_hi M)
  rw [ofFracM_add M (by decide) (by decide)] at hs
  exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))

theorem ln3_lo : ofFracM M 1098612287 1000000000 <ₘ M.ln (ofNatM M 3) := by
  have heq : ofNatM M 3 = ofNatM M 2 *ₘ ofFracM M 3 2 := by
    rw [← ofFracM_one M 2, ofFracM_mul M Nat.one_pos (by decide), ← ofFracM_one M 3]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  rw [heq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have hs := add_lt_add_M M (ln2_lo M) (ln_3_2_lo M)
  rw [ofFracM_add M (by decide) (by decide)] at hs
  exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs

theorem ln3_hi : M.ln (ofNatM M 3) <ₘ ofFracM M 1098612290 1000000000 := by
  have heq : ofNatM M 3 = ofNatM M 2 *ₘ ofFracM M 3 2 := by
    rw [← ofFracM_one M 2, ofFracM_mul M Nat.one_pos (by decide), ← ofFracM_one M 3]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  rw [heq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have hs := add_lt_add_M M (ln2_hi M) (ln_3_2_hi M)
  rw [ofFracM_add M (by decide) (by decide)] at hs
  exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))

theorem w3_lower : ofFracM M 849 10000 <ₘ wM M (ofNatM M 3) := by
  have hlo : ofFracM M 1098 1000 <ₘ M.ln (ofNatM M 3) :=
    M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) (ln3_lo M)
  have hhi : M.ln (ofNatM M 3) <ₘ ofFracM M 1099 1000 :=
    M.lt_trans _ _ _ (ln3_hi M) (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
  have hll_step : ofFracM M 934 10000 <ₘ M.ln (ofFracM M 549 500) :=
    ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 0) (by decide)
  have h549 : ofFracM M 549 500 = ofFracM M 1098 1000 :=
    M.le_antisymm _ _
      (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  rw [h549] at hll_step
  have hll : ofFracM M 934 10000 <ₘ M.ln (M.ln (ofNatM M 3)) :=
    M.lt_trans _ _ _ hll_step
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) hlo)
  have h1 := nat_mul_w_gt M (k := 1) (p := 849) (q := 10000) (x := ofNatM M 3)
    (by decide) (by decide) (by decide) (by decide) hll hhi
    (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) (by decide)
  have hone : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
  rwa [hone, one_mulM M] at h1

theorem w4_lower : ofFracM M 235 1000 <ₘ wM M (ofNatM M 4) := by
  have hln4_eq : M.ln (ofNatM M 4) = ofNatM M 2 *ₘ M.ln (ofNatM M 2) :=
    ln_pow_ofNat M 2 2 (by decide)
  have hlo : ofFracM M 1386 1000 <ₘ M.ln (ofNatM M 4) := by
    rw [hln4_eq]
    have h2 := M.mul_lt_mul_of_pos_left (ofNatM M 2) _ _ (ofNatM_pos M (by decide)) (ln2_lo M)
    rw [ofNatM_mul_ofFracM M 2 _ _ (by decide)] at h2
    exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) h2
  have hhi : M.ln (ofNatM M 4) <ₘ ofFracM M 1387 1000 := by
    rw [hln4_eq]
    have h2 := M.mul_lt_mul_of_pos_left (ofNatM M 2) _ _ (ofNatM_pos M (by decide)) (ln2_hi M)
    rw [ofNatM_mul_ofFracM M 2 _ _ (by decide)] at h2
    exact M.lt_trans _ _ _ h2 (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
  have hll_step : ofFracM M 326 1000 <ₘ M.ln (ofFracM M 693 500) :=
    ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 1) (by decide)
  have h693 : ofFracM M 693 500 = ofFracM M 1386 1000 :=
    M.le_antisymm _ _
      (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  rw [h693] at hll_step
  have hll : ofFracM M 326 1000 <ₘ M.ln (M.ln (ofNatM M 4)) :=
    M.lt_trans _ _ _ hll_step
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) hlo)
  have h1 := nat_mul_w_gt M (k := 1) (p := 235) (q := 1000) (x := ofNatM M 4)
    (by decide) (by decide) (by decide) (by decide) hll hhi
    (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) (by decide)
  have hone : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
  rwa [hone, one_mulM M] at h1

/-- `15 < e^e < 16`, proved strictly from `ln_ratio` bounds (no `exp` Taylor axiom needed). -/
theorem ee_bounds :
    ofNatM M 15 <ₘ M.exp (M.exp Iₘ) ∧ M.exp (M.exp Iₘ) <ₘ ofNatM M 16 := by
  have hln16_eq : M.ln (ofNatM M 16) = ofNatM M 4 *ₘ M.ln (ofNatM M 2) :=
    ln_pow_ofNat M 2 4 (by decide)
  have hln16_lo : ofFracM M 272 100 <ₘ M.ln (ofNatM M 16) := by
    rw [hln16_eq]
    have h4 := M.mul_lt_mul_of_pos_left (ofNatM M 4) _ _ (ofNatM_pos M (by decide)) (ln2_lo M)
    rw [ofNatM_mul_ofFracM M 4 _ _ (by decide)] at h4
    exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) h4
  have hln16_hi : M.ln (ofNatM M 16) <ₘ ofFracM M 2773 1000 := by
    rw [hln16_eq]
    have h4 := M.mul_lt_mul_of_pos_left (ofNatM M 4) _ _ (ofNatM_pos M (by decide)) (ln2_hi M)
    rw [ofNatM_mul_ofFracM M 4 _ _ (by decide)] at h4
    exact M.lt_trans _ _ _ h4 (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
  have hln16_15 : ofFracM M 2 31 <ₘ M.ln (ofFracM M 16 15) :=
    ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 1) (by decide)
  have hln15_hi : M.ln (ofNatM M 15) <ₘ ofFracM M 271 100 := by
    have h15_eq : ofNatM M 15 = divM M (ofNatM M 16) (ofFracM M 16 15) := by
      rw [← ofFracM_one M 16, ofFracM_div M (by decide) Nat.one_pos (by decide), ← ofFracM_one M 15]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
    rw [h15_eq, ln_divM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
    have hs := sub_lt_sub_M M hln16_hi hln16_15
    rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
    exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
  have h271_lt_e : ofFracM M 271 100 <ₘ M.exp Iₘ := by
    have hln_271 : M.ln (ofFracM M 271 200) <ₘ ofFracM M 30381 100000 :=
      ln_ratio_lt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
    have h271_eq : ofFracM M 271 100 = ofNatM M 2 *ₘ ofFracM M 271 200 := by
      rw [← ofFracM_one M 2, ofFracM_mul M Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have hln : M.ln (ofFracM M 271 100) <ₘ Iₘ := by
      rw [h271_eq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := add_lt_add_M M (ln2_hi M) hln_271
      rw [ofFracM_add M (by decide) (by decide)] at hs
      have h1_eq : Iₘ = ofFracM M 1 1 := by
        rw [ofFracM_one M]; simp [ofNatM, zero_addM M]
      rw [h1_eq]
      exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) Nat.one_pos (by decide))
    have hexp := exp_strictMonoM M hln
    rwa [M.exp_ln _ (ofFracM_pos M (by decide) (by decide))] at hexp
  have he_lt_272 : M.exp Iₘ <ₘ ofFracM M 272 100 := by
    have hln_272 : ofFracM M 30748 100000 <ₘ M.ln (ofFracM M 34 25) :=
      ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
    have h272_eq : ofFracM M 272 100 = ofNatM M 2 *ₘ ofFracM M 34 25 := by
      rw [← ofFracM_one M 2, ofFracM_mul M Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have hln : Iₘ <ₘ M.ln (ofFracM M 272 100) := by
      rw [h272_eq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := add_lt_add_M M (ln2_lo M) hln_272
      rw [ofFracM_add M (by decide) (by decide)] at hs
      have h1_eq : Iₘ = ofFracM M 1 1 := by
        rw [ofFracM_one M]; simp [ofNatM, zero_addM M]
      rw [h1_eq]
      exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M Nat.one_pos (by decide) (by decide)) hs
    have hexp := exp_strictMonoM M hln
    rwa [M.exp_ln _ (ofFracM_pos M (by decide) (by decide))] at hexp
  constructor
  · have h := exp_strictMonoM M (M.lt_trans _ _ _ hln15_hi h271_lt_e)
    rwa [M.exp_ln _ (ofNatM_pos M (by decide))] at h
  · have h := exp_strictMonoM M (M.lt_trans _ _ _ he_lt_272 hln16_lo)
    rwa [M.exp_ln _ (ofNatM_pos M (by decide))] at h

/-! ### Certified bounds for P16 + 2 (closing Erdos1203.lean analytic gap) -/

def P16 : Nat := 32589158477190044730
def N16 : Nat := P16 + 2

theorem ln_P16_add_2_bounds :
    ofFracM M 4493051 100000 <ₘ M.ln (ofNatM M N16) ∧
    M.ln (ofNatM M N16) <ₘ ofFracM M 4493052 100000 := by
  have hN_pos : Zₘ <ₘ ofNatM M N16 := ofNatM_pos M (by decide)
  have h2_65_pos : Zₘ <ₘ ofNatM M (2 ^ 65) := ofNatM_pos M (Nat.pow_pos (by decide))
  have hratio_eq : ofNatM M N16 = divM M (ofNatM M (2 ^ 65)) (ofFracM M (2 ^ 65) N16) := by
    rw [← ofFracM_one M (2 ^ 65), ofFracM_div M (by decide) Nat.one_pos (by decide),
        ← ofFracM_one M N16]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  have hln_eq : M.ln (ofNatM M N16) =
      subM M (ofNatM M 65 *ₘ M.ln (ofNatM M 2)) (M.ln (ofFracM M (2 ^ 65) N16)) := by
    rw [hratio_eq, ln_divM M h2_65_pos (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide)),
        ln_pow_ofNat M 2 65 (by decide)]
  -- Bracket 2^65 / N16 between 113207857/10^8 and 113207858/10^8
  have hr_lo : ofFracM M 113207857 100000000 <ₘ ofFracM M (2 ^ 65) N16 :=
    ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)
  have hr_hi : ofFracM M (2 ^ 65) N16 <ₘ ofFracM M 113207858 100000000 :=
    ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)
  have hln_r_lo : ofFracM M 1240553 10000000 <ₘ M.ln (ofFracM M (2 ^ 65) N16) := by
    have ha := ln_ratio_gt M (p := 113207857) (q := 100000000) (N := 3)
      (a := 1240553) (b := 10000000) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact M.lt_trans _ _ _ ha
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide)) hr_lo)
  have hln_r_hi : M.ln (ofFracM M (2 ^ 65) N16) <ₘ ofFracM M 1240554 10000000 := by
    have ha := ln_ratio_lt M (p := 113207858) (q := 100000000) (N := 3)
      (a := 1240554) (b := 10000000) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact M.lt_trans _ _ _
      (ln_strictMonoM M (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide))
        (ofFracM_pos M (by decide) (by decide)) hr_hi) ha
  have h65_lo : ofFracM M 45054566700 1000000000 <ₘ ofNatM M 65 *ₘ M.ln (ofNatM M 2) := by
    have h := M.mul_lt_mul_of_pos_left (ofNatM M 65) _ _ (ofNatM_pos M (by decide)) (ln2_lo M)
    rw [ofNatM_mul_ofFracM M 65 _ _ (by decide)] at h
    exact M.lt_of_le_of_lt _ _ _ (ofFracM_le_ofFracM M (by decide) (by decide) (by decide)) h
  have h65_hi : ofNatM M 65 *ₘ M.ln (ofNatM M 2) <ₘ ofFracM M 45054566765 1000000000 := by
    have h := M.mul_lt_mul_of_pos_left (ofNatM M 65) _ _ (ofNatM_pos M (by decide)) (ln2_hi M)
    rw [ofNatM_mul_ofFracM M 65 _ _ (by decide)] at h
    exact M.lt_of_lt_of_le _ _ _ h (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  constructor
  · rw [hln_eq]
    have hs := sub_lt_sub_M M h65_lo hln_r_hi
    rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
    exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs
  · rw [hln_eq]
    have hs := sub_lt_sub_M M h65_hi hln_r_lo
    rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
    exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))

theorem ln_ln_P16_add_2_bounds :
    ofFracM M 3805117 1000000 <ₘ M.ln (M.ln (ofNatM M N16)) ∧
    M.ln (M.ln (ofNatM M N16)) <ₘ ofFracM M 3805118 1000000 := by
  obtain ⟨hlo, hhi⟩ := ln_P16_add_2_bounds M
  -- ln(48) = 4*ln2 + ln3
  have h48_eq : M.ln (ofNatM M 48) = ofNatM M 4 *ₘ M.ln (ofNatM M 2) +ₘ M.ln (ofNatM M 3) := by
    have : ofNatM M 48 = ofNatM M (2 ^ 4) *ₘ ofNatM M 3 := by
      rw [← ofNatM_mul M]
    rw [this, ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide)),
        ln_pow_ofNat M 2 4 (by decide)]
  have h48_lo : ofFracM M 3871201007 1000000000 <ₘ M.ln (ofNatM M 48) := by
    rw [h48_eq]
    have h4 := M.mul_lt_mul_of_pos_left (ofNatM M 4) _ _ (ofNatM_pos M (by decide)) (ln2_lo M)
    rw [ofNatM_mul_ofFracM M 4 _ _ (by decide)] at h4
    have hs := add_lt_add_M M h4 (ln3_lo M)
    rw [ofFracM_add M (by decide) (by decide)] at hs
    exact M.lt_of_le_of_lt _ _ _ (ofFracM_le_ofFracM M (by decide) (by decide) (by decide)) hs
  have h48_hi : M.ln (ofNatM M 48) <ₘ ofFracM M 3871201014 1000000000 := by
    rw [h48_eq]
    have h4 := M.mul_lt_mul_of_pos_left (ofNatM M 4) _ _ (ofNatM_pos M (by decide)) (ln2_hi M)
    rw [ofNatM_mul_ofFracM M 4 _ _ (by decide)] at h4
    have hs := add_lt_add_M M h4 (ln3_hi M)
    rw [ofFracM_add M (by decide) (by decide)] at hs
    exact M.lt_of_lt_of_le _ _ _ hs (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  have hr1_hi : M.ln (ofFracM M 4800000 4493051) <ₘ ofFracM M 6608394 100000000 :=
    ln_ratio_lt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
  have hr2_lo : ofFracM M 6608371 100000000 <ₘ M.ln (ofFracM M 4800000 4493052) :=
    ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
  constructor
  · have heq : ofFracM M 4493051 100000 = divM M (ofNatM M 48) (ofFracM M 4800000 4493051) := by
      rw [← ofFracM_one M 48, ofFracM_div M (by decide) Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have h1 : ofFracM M 3805117 1000000 <ₘ M.ln (ofFracM M 4493051 100000) := by
      rw [heq, ln_divM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := sub_lt_sub_M M h48_lo hr1_hi
      rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
      exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs
    exact M.lt_trans _ _ _ h1
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) hlo)
  · have heq : ofFracM M 4493052 100000 = divM M (ofNatM M 48) (ofFracM M 4800000 4493052) := by
      rw [← ofFracM_one M 48, ofFracM_div M (by decide) Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have h1 : M.ln (ofFracM M 4493052 100000) <ₘ ofFracM M 3805118 1000000 := by
      rw [heq, ln_divM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := sub_lt_sub_M M h48_hi hr2_lo
      rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
      exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
    exact M.lt_trans _ _ _
      (ln_strictMonoM M (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo)
        (ofFracM_pos M (by decide) (by decide)) hhi) h1

theorem sixteen_w_P16_add_2_gt_135502 :
    ofFracM M 135502 100000 <ₘ ofNatM M 16 *ₘ wM M (ofNatM M N16) := by
  obtain ⟨hlo, hhi⟩ := ln_P16_add_2_bounds M
  obtain ⟨hll_lo, _⟩ := ln_ln_P16_add_2_bounds M
  exact nat_mul_w_gt M (k := 16) (by decide) (by decide) (by decide) (by decide)
    hll_lo hhi (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) (by decide)

theorem sixteen_w_P16_add_2_gt_27_20 :
    ofFracM M 27 20 <ₘ ofNatM M 16 *ₘ wM M (ofNatM M N16) :=
  M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
    (sixteen_w_P16_add_2_gt_135502 M)

theorem w_P16_add_2_lt_w3 : wM M (ofNatM M N16) <ₘ wM M (ofNatM M 3) := by
  obtain ⟨hlo, _⟩ := ln_P16_add_2_bounds M
  obtain ⟨_, hll_hi⟩ := ln_ln_P16_add_2_bounds M
  have h1 := w_lt_ofFrac M (p := 849) (q := 10000) (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_hi hlo (by decide)
  exact M.lt_trans _ _ _ h1 (w3_lower M)

/-- Complete analytic uniform bound for `Erdos1203.lean`:
for every `3 <= k <= P16 + 2`, `16 * w(k) > 135502 / 100000 > 27 / 20`. -/
theorem P16_uniform_analytic {k : Nat} (hk3 : 3 ≤ k) (hkhi : k ≤ N16) :
    ofFracM M 135502 100000 <ₘ ofNatM M 16 *ₘ wM M (ofNatM M k) := by
  have hbase := sixteen_w_P16_add_2_gt_135502 M
  have hmin : wM M (ofNatM M N16) ≤ₘ wM M (ofNatM M k) := by
    obtain ⟨hee_lo, hee_hi⟩ := ee_bounds M
    rcases M.le_total (ofNatM M k) (M.exp (M.exp Iₘ)) with hle | hge
    · have hw3 : wM M (ofNatM M 3) ≤ₘ wM M (ofNatM M k) := by
        rcases Nat.lt_or_eq_of_le hk3 with hlt | rfl
        · have hone : Iₘ = ofNatM M 1 := by simp [ofNatM, zero_addM M]
          exact M.le_of_lt _ _ (w_strictInc_on M (hone ▸ ofNatM_lt_ofNatM M (by decide))
            (ofNatM_lt_ofNatM M hlt) hle)
        · exact M.le_refl _
      exact M.le_trans _ _ _ (M.le_of_lt _ _ (w_P16_add_2_lt_w3 M)) hw3
    · rcases Nat.lt_or_eq_of_le hkhi with hlt | rfl
      · exact M.le_of_lt _ _ (w_strictDec_on M hge (ofNatM_lt_ofNatM M hlt))
      · exact M.le_refl _
  exact M.lt_of_lt_of_le _ _ _ hbase
    (M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hmin)

/-! ### Improved uniform bound: P9 + 3 beats 16 * w(P16 + 2) = 1.3550229418... -/

def P9 : Nat := 223092870
def N9 : Nat := P9 + 3

theorem ln_P9_add_3_bounds :
    ofFracM M 1922309 100000 <ₘ M.ln (ofNatM M N9) ∧
    M.ln (ofNatM M N9) <ₘ ofFracM M 1922310 100000 := by
  have h2_28_pos : Zₘ <ₘ ofNatM M (2 ^ 28) := ofNatM_pos M (Nat.pow_pos (by decide))
  have hratio_eq : ofNatM M N9 = divM M (ofNatM M (2 ^ 28)) (ofFracM M (2 ^ 28) N9) := by
    rw [← ofFracM_one M (2 ^ 28), ofFracM_div M (by decide) Nat.one_pos (by decide),
        ← ofFracM_one M N9]
    exact M.le_antisymm _ _
      (ofFracM_le_ofFracM M Nat.one_pos (by decide) (by decide))
      (ofFracM_le_ofFracM M (by decide) Nat.one_pos (by decide))
  have hln_eq : M.ln (ofNatM M N9) =
      subM M (ofNatM M 28 *ₘ M.ln (ofNatM M 2)) (M.ln (ofFracM M (2 ^ 28) N9)) := by
    rw [hratio_eq, ln_divM M h2_28_pos (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide)),
        ln_pow_ofNat M 2 28 (by decide)]
  have hr_lo : ofFracM M 120324532 100000000 <ₘ ofFracM M (2 ^ 28) N9 :=
    ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)
  have hr_hi : ofFracM M (2 ^ 28) N9 <ₘ ofFracM M 120324533 100000000 :=
    ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)
  have hln_r_lo : ofFracM M 18502218 100000000 <ₘ M.ln (ofFracM M (2 ^ 28) N9) := by
    have ha := ln_ratio_gt M (p := 120324532) (q := 100000000) (N := 3)
      (a := 18502218) (b := 100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact M.lt_trans _ _ _ ha
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide)) hr_lo)
  have hln_r_hi : M.ln (ofFracM M (2 ^ 28) N9) <ₘ ofFracM M 18502235 100000000 := by
    have ha := ln_ratio_lt M (p := 120324533) (q := 100000000) (N := 3)
      (a := 18502235) (b := 100000000) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact M.lt_trans _ _ _
      (ln_strictMonoM M (ofFracM_pos M (Nat.pow_pos (by decide)) (by decide))
        (ofFracM_pos M (by decide) (by decide)) hr_hi) ha
  have h28_lo : ofFracM M 19408121040 1000000000 <ₘ ofNatM M 28 *ₘ M.ln (ofNatM M 2) := by
    have h := M.mul_lt_mul_of_pos_left (ofNatM M 28) _ _ (ofNatM_pos M (by decide)) (ln2_lo M)
    rw [ofNatM_mul_ofFracM M 28 _ _ (by decide)] at h
    exact M.lt_of_le_of_lt _ _ _ (ofFracM_le_ofFracM M (by decide) (by decide) (by decide)) h
  have h28_hi : ofNatM M 28 *ₘ M.ln (ofNatM M 2) <ₘ ofFracM M 19408121068 1000000000 := by
    have h := M.mul_lt_mul_of_pos_left (ofNatM M 28) _ _ (ofNatM_pos M (by decide)) (ln2_hi M)
    rw [ofNatM_mul_ofFracM M 28 _ _ (by decide)] at h
    exact M.lt_of_lt_of_le _ _ _ h (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  constructor
  · rw [hln_eq]
    have hs := sub_lt_sub_M M h28_lo hln_r_hi
    rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
    exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs
  · rw [hln_eq]
    have hs := sub_lt_sub_M M h28_hi hln_r_lo
    rw [ofFracM_sub M (by decide) (by decide) (by decide)] at hs
    exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))

theorem ln_ln_P9_add_3_bounds :
    ofFracM M 2956112 1000000 <ₘ M.ln (M.ln (ofNatM M N9)) ∧
    M.ln (M.ln (ofNatM M N9)) <ₘ ofFracM M 2956113 1000000 := by
  obtain ⟨hlo, hhi⟩ := ln_P9_add_3_bounds M
  -- ln(18) = ln2 + 2*ln3
  have h18_eq : M.ln (ofNatM M 18) = M.ln (ofNatM M 2) +ₘ ofNatM M 2 *ₘ M.ln (ofNatM M 3) := by
    have : ofNatM M 18 = ofNatM M 2 *ₘ ofNatM M (3 ^ 2) := by rw [← ofNatM_mul M]
    rw [this, ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide)),
        ln_pow_ofNat M 3 2 (by decide)]
  have h18_lo : ofFracM M 2890371754 1000000000 <ₘ M.ln (ofNatM M 18) := by
    rw [h18_eq]
    have h2 := M.mul_lt_mul_of_pos_left (ofNatM M 2) _ _ (ofNatM_pos M (by decide)) (ln3_lo M)
    rw [ofNatM_mul_ofFracM M 2 _ _ (by decide)] at h2
    have hs := add_lt_add_M M (ln2_lo M) h2
    rw [ofFracM_add M (by decide) (by decide)] at hs
    exact M.lt_of_le_of_lt _ _ _ (ofFracM_le_ofFracM M (by decide) (by decide) (by decide)) hs
  have h18_hi : M.ln (ofNatM M 18) <ₘ ofFracM M 2890371761 1000000000 := by
    rw [h18_eq]
    have h2 := M.mul_lt_mul_of_pos_left (ofNatM M 2) _ _ (ofNatM_pos M (by decide)) (ln3_hi M)
    rw [ofNatM_mul_ofFracM M 2 _ _ (by decide)] at h2
    have hs := add_lt_add_M M (ln2_hi M) h2
    rw [ofFracM_add M (by decide) (by decide)] at hs
    exact M.lt_of_lt_of_le _ _ _ hs (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
  have hr1_lo : ofFracM M 6574040 100000000 <ₘ M.ln (ofFracM M 1922309 1800000) :=
    ln_ratio_gt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
  have hr2_hi : M.ln (ofFracM M 1922310 1800000) <ₘ ofFracM M 6574093 100000000 :=
    ln_ratio_lt M (by decide) (by decide) (by decide) (by decide) (N := 2) (by decide)
  constructor
  · have heq : ofFracM M 1922309 100000 = ofNatM M 18 *ₘ ofFracM M 1922309 1800000 := by
      rw [← ofFracM_one M 18, ofFracM_mul M Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have h1 : ofFracM M 2956112 1000000 <ₘ M.ln (ofFracM M 1922309 100000) := by
      rw [heq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := add_lt_add_M M h18_lo hr1_lo
      rw [ofFracM_add M (by decide) (by decide)] at hs
      exact M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide)) hs
    exact M.lt_trans _ _ _ h1
      (ln_strictMonoM M (ofFracM_pos M (by decide) (by decide))
        (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) hlo)
  · have heq : ofFracM M 1922310 100000 = ofNatM M 18 *ₘ ofFracM M 1922310 1800000 := by
      rw [← ofFracM_one M 18, ofFracM_mul M Nat.one_pos (by decide)]
      exact M.le_antisymm _ _
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
        (ofFracM_le_ofFracM M (by decide) (by decide) (by decide))
    have h1 : M.ln (ofFracM M 1922310 100000) <ₘ ofFracM M 2956113 1000000 := by
      rw [heq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
      have hs := add_lt_add_M M h18_hi hr2_hi
      rw [ofFracM_add M (by decide) (by decide)] at hs
      exact M.lt_trans _ _ _ hs (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
    exact M.lt_trans _ _ _
      (ln_strictMonoM M (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo)
        (ofFracM_pos M (by decide) (by decide)) hhi) h1

theorem nine_w_P9_add_3_gt_138401 :
    ofFracM M 138401 100000 <ₘ ofNatM M 9 *ₘ wM M (ofNatM M N9) := by
  obtain ⟨hlo, hhi⟩ := ln_P9_add_3_bounds M
  obtain ⟨hll_lo, _⟩ := ln_ln_P9_add_3_bounds M
  exact nat_mul_w_gt M (k := 9) (by decide) (by decide) (by decide) (by decide)
    hll_lo hhi (M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hlo) (by decide)

theorem nine_w_P9_add_3_gt_27_20 :
    ofFracM M 27 20 <ₘ ofNatM M 9 *ₘ wM M (ofNatM M N9) :=
  M.lt_trans _ _ _ (ofFracM_lt_ofFracM M (by decide) (by decide) (by decide))
    (nine_w_P9_add_3_gt_138401 M)

theorem w_P9_add_3_lt_w4 : wM M (ofNatM M N9) <ₘ wM M (ofNatM M 4) := by
  obtain ⟨hlo, _⟩ := ln_P9_add_3_bounds M
  obtain ⟨_, hll_hi⟩ := ln_ln_P9_add_3_bounds M
  have h1 := w_lt_ofFrac M (p := 235) (q := 1000) (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_hi hlo (by decide)
  exact M.lt_trans _ _ _ h1 (w4_lower M)

/-- Analytic uniform bound on `[4, P9 + 3]`: `9 * w(k) > 138401 / 100000 = 1.38401`. -/
theorem P9_uniform_analytic {k : Nat} (hk4 : 4 ≤ k) (hkhi : k ≤ N9) :
    ofFracM M 138401 100000 <ₘ ofNatM M 9 *ₘ wM M (ofNatM M k) := by
  have hbase := nine_w_P9_add_3_gt_138401 M
  have hmin : wM M (ofNatM M N9) ≤ₘ wM M (ofNatM M k) := by
    rcases M.le_total (ofNatM M k) (M.exp (M.exp Iₘ)) with hle | hge
    · have hw4 : wM M (ofNatM M 4) ≤ₘ wM M (ofNatM M k) := by
        rcases Nat.lt_or_eq_of_le hk4 with hlt | rfl
        · have hone : Iₘ = ofNatM M 1 := by simp [ofNatM, zero_addM M]
          exact M.le_of_lt _ _ (w_strictInc_on M (hone ▸ ofNatM_lt_ofNatM M (by decide))
            (ofNatM_lt_ofNatM M hlt) hle)
        · exact M.le_refl _
      exact M.le_trans _ _ _ (M.le_of_lt _ _ (w_P9_add_3_lt_w4 M)) hw4
    · rcases Nat.lt_or_eq_of_le hkhi with hlt | rfl
      · exact M.le_of_lt _ _ (w_strictDec_on M hge (ofNatM_lt_ofNatM M hlt))
      · exact M.le_refl _
  exact M.lt_of_lt_of_le _ _ _ hbase
    (M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hmin)

end Bounds

/-! ### Standalone arithmetic core for P9 (skipping k = 3) -/

def primes9 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def listProd : List Nat → Nat
  | [] => 1
  | a :: l => a * listProd l

def IsPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range (p + 1)).all (fun d => decide (d ∣ p → d = 1 ∨ d = p))

def omega (n : Nat) : Nat :=
  (List.range (n + 1)).countP (fun d => IsPrime d && decide (d ∣ n))

theorem P9_eq_listProd : P9 = listProd primes9 := rfl
theorem primes9_length : primes9.length = 9 := rfl
theorem primes9_nodup : primes9.Nodup := by decide
theorem primes9_isPrime : ∀ p ∈ primes9, IsPrime p = true := by decide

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
      have hmem' : ∀ b, b ∈ l → b ∈ xs.eraseP (fun x => decide (x = a)) := by
        intro b hb
        have hbxs : b ∈ xs := hmem b (by simp [hb])
        have hbne : b ≠ a := fun h => by subst b; exact hnd_split.1 hb
        have hneg : ¬ (fun x => decide (x = a)) b := by simp [hbne]
        exact (List.mem_eraseP_of_neg (p := fun x => decide (x = a)) hneg).2 hbxs
      have hsat' : ∀ b, b ∈ l → p b = true := fun b hb => hsat b (by simp [hb])
      have ih' := ih (xs := xs.eraseP (fun x => decide (x = a))) hmem' hsat' hnd_split.2
      have h_eq := countP_eraseP_of_decide_eq p a ha_xs hpa
      have h2 : l.length + 1 ≤ xs.countP p := by omega
      simpa [List.length_cons] using h2

theorem mem_dvd_listProd {l : List Nat} (p : Nat) (hp : p ∈ l) : p ∣ listProd l := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
      rw [List.mem_cons] at hp
      rcases hp with rfl | hpl
      · simp only [listProd]; exact Nat.dvd_mul_right p (listProd l)
      · simp only [listProd]; exact Nat.dvd_mul_left_of_dvd (ih hpl) q

theorem P9_dvd_omega_ge_9 {m : Nat} (hm : 0 < m) (h : P9 ∣ m) : 9 ≤ omega m := by
  have hdvd : ∀ p ∈ primes9, p ∣ m := fun p hp =>
    Nat.dvd_trans (P9_eq_listProd ▸ mem_dvd_listProd p hp) h
  have hmem : ∀ p, p ∈ primes9 → p ∈ List.range (m + 1) := fun p hp =>
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm (hdvd p hp)))
  have hsat : ∀ p, p ∈ primes9 → (IsPrime p && decide (p ∣ m)) = true := fun p hp => by
    rw [Bool.and_eq_true]
    exact ⟨primes9_isPrime p hp, decide_eq_true (hdvd p hp)⟩
  have hge := countP_ge_of_nodup_subset (xs := List.range (m + 1)) (l := primes9)
    (p := fun d => IsPrime d && decide (d ∣ m)) hmem hsat primes9_nodup
  simpa [omega, primes9_length] using hge

/-- For every `n`, there exists `k` with `4 <= k <= P9 + 3` and `9 <= omega (n + k)`. -/
theorem P9_uniform_omega (n : Nat) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ N9 ∧ 9 ≤ omega (n + k) := by
  let r := n % P9
  have hPpos : 0 < P9 := by decide
  have hrlt : r < P9 := Nat.mod_lt n hPpos
  let k0 := P9 - r
  have hk0_dvd : P9 ∣ (n + k0) := by
    have hdiv : P9 ∣ (n - r) := Nat.dvd_sub_mod n
    have hrle : r ≤ n := Nat.mod_le n P9
    have heq : n + k0 = (n - r) + P9 := by dsimp [k0]; omega
    rw [heq]
    exact Nat.dvd_add hdiv ⟨1, by omega⟩
  by_cases hk0_ge4 : 4 ≤ k0
  · refine ⟨k0, hk0_ge4, by dsimp [k0, N9]; omega, P9_dvd_omega_ge_9 (by omega) hk0_dvd⟩
  · have hdvd2 : P9 ∣ (n + (k0 + P9)) := by
      have h1 : P9 ∣ (n + k0 + P9) := Nat.dvd_add hk0_dvd ⟨1, by simp⟩
      simpa [Nat.add_assoc] using h1
    have hP9_ge3 : 3 ≤ P9 := by decide
    refine ⟨k0 + P9, by omega, by dsimp [k0, N9]; omega,
      P9_dvd_omega_ge_9 (by omega) hdvd2⟩

/-- Full combined uniform bound for Erdos #1203:
for every `n : Nat`, there exists `k` with `3 <= k <= P9 + 3` such that
`omega (n + k) * w(k) > 138401 / 100000 = 1.38401 > 1.3550229418... > 27 / 20`. -/
theorem P9_uniform_lower_bound_full {α : Type} (M : LogExpModel α) (n : Nat) :
    ∃ k : Nat, 3 ≤ k ∧ k ≤ N9 ∧
      M.lt (ofFracM M 138401 100000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) := by
  obtain ⟨k, hk4, hkhi, homega⟩ := P9_uniform_omega n
  refine ⟨k, by omega, hkhi, ?_⟩
  have h1 := P9_uniform_analytic M hk4 hkhi
  have hw_pos : M.lt M.zero (wM M (ofNatM M k)) := by
    have hlt := M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) h1
    rcases M.le_total M.zero (wM M (ofNatM M k)) with hle | hge
    · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
      · exact hpos
      · rw [← heq, mul_zeroM M] at hlt
        exact False.elim (M.lt_irrefl _ hlt)
    · have hm := M.mul_le_mul_of_nonneg_left (ofNatM M 9) _ _
        (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hge
      rw [mul_zeroM M] at hm
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ hlt hm))
  have h9_le : M.le (ofNatM M 9) (ofNatM M (omega (n + k))) := by
    rcases Nat.lt_or_eq_of_le homega with hlt | heq
    · exact M.le_of_lt _ _ (ofNatM_lt_ofNatM M hlt)
    · rw [heq]; exact M.le_refl _
  exact M.lt_of_lt_of_le _ _ _ h1
    (mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hw_pos) h9_le)

#print axioms P16_uniform_analytic
#print axioms sixteen_w_P16_add_2_gt_135502
#print axioms sixteen_w_P16_add_2_gt_27_20
#print axioms P9_uniform_analytic
#print axioms P9_uniform_omega
#print axioms P9_uniform_lower_bound_full

end Erdos1203Analytic
