/-
Erdos Problem #1203: two-shift smooth-pair liminf bounds
  - `5 * w(425) >= 5 * w(432) > 1485 / 1000 = 1.485` (for `P4 = 210`, 7-smooth pairs)
  - `7 * w(60063) >= 7 * w(62208) > 1522 / 1000 = 1.522` (for `P6 = 30030`, 13-smooth pairs)

Standalone zero-Mathlib Lean 4.37.1 formalization (`import Init` only, zero `sorry`,
zero `native_decide`, zero custom axioms, strictly standard axioms).

Does NOT overwrite `Erdos1203.lean` or `Erdos1203Analytic.lean`.

Relation to `Erdos1203Analytic.lean`:
- `Erdos1203Analytic.lean` proves unconditionally for ALL `n : Nat`:
    `F(n) >= 9 * w(P9 + 3) = 1.384012740186... > 138401 / 100000`.
- This file proves, using the exact same `LogExpModel` + kernel-checked `QNat`
  interface (passed as parameters, NOT Lean `axiom`s):
  1. `P4_liminf_bound_of_no_7smooth_pair`:
     Given any `U` such that no pair `(u, u + 1)` with `u >= U` is both 7-smooth
     (by Stormer 1897 / Lehmer 1964, `U = 4375` suffices), for ALL `n >= 210 * U`
     there exists `k` with `6 <= k <= 425` such that
       `omega (n + k) * w(k) > 1485 / 1000 = 1.485` (`+0.10099` over `1.38401`).
  2. `P6_liminf_bound_of_no_13smooth_pair`:
     Given any `U` such that no pair `(u, u + 1)` with `u >= U` is both 13-smooth
     (by Stormer 1897 / Lehmer 1964, finite effective `U` exists), for ALL `n >= 30030 * U`
     there exists `k` with `4 <= k <= 60063` such that
       `omega (n + k) * w(k) > 1522 / 1000 = 1.522` (`+0.13799` over `1.38401`).

Author: @staccoverflow
-/

import Init

namespace Erdos1203Liminf

/-! ### Exact rational arithmetic (`Nat` pairs, kernel-decidable) -/

structure QNat where
  num : Nat
  den : Nat
  hden : 0 < den

def QNat.pow (x : QNat) : Nat → QNat
  | 0 => ⟨1, 1, Nat.one_pos⟩
  | n + 1 =>
      let r := QNat.pow x n
      ⟨x.num * r.num, x.den * r.den, Nat.mul_pos x.hden r.hden⟩

def QNat.add (a b : QNat) : QNat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QNat.mul (a b : QNat) : QNat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def atanhSumQ (u : QNat) : Nat → QNat
  | 0 => u
  | n + 1 =>
      let prev := atanhSumQ u n
      let p := u.pow (2 * (n + 1) + 1)
      let term : QNat := ⟨p.num, p.den * (2 * (n + 1) + 1), Nat.mul_pos p.hden (Nat.succ_pos _)⟩
      prev.add term

def atanhLoQ (p q N : Nat) (h : p + q > 0) : QNat :=
  let u : QNat := ⟨p - q, p + q, h⟩
  let s := atanhSumQ u N
  ⟨2 * s.num, s.den, s.hden⟩

def atanhRemQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  let num := 2 * (p - q) ^ (2 * N + 3)
  let den := (2 * N + 3) * (p + q) ^ (2 * N + 1) * (4 * p * q)
  have hsum : 0 < p + q := Nat.add_pos_left hp q
  have hden : 0 < den :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hsum))
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hq)
  ⟨num, den, hden⟩

def atanhHiQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  (atanhLoQ p q N (Nat.add_pos_left hp q)).add (atanhRemQ p q N hp hq)

/-! ### Minimal ordered-field + `(exp, ln)` model (structure parameter, NOT a Lean axiom) -/

def ofNatAux {α : Type} (z o : α) (ad : α → α → α) : Nat → α
  | 0 => z
  | n + 1 => ad (ofNatAux z o ad n) o

structure LogExpModel (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  le : α → α → Prop
  lt : α → α → Prop
  exp : α → α
  ln : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_or_eq_of_le : ∀ a b, le a b → lt a b ∨ a = b
  add_le_add_left : ∀ c a b, le a b → le (add c a) (add c b)
  add_lt_add_left : ∀ c a b, lt a b → lt (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ c a b, le zero c → le a b → le (mul c a) (mul c b)
  mul_lt_mul_of_pos_left : ∀ c a b, lt zero c → lt a b → lt (mul c a) (mul c b)
  exp_zero : exp zero = one
  exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)
  exp_pos : ∀ x, lt zero (exp x)
  ln_exp : ∀ x, ln (exp x) = x
  exp_ln : ∀ x, lt zero x → exp (ln x) = x
  one_add_lt_exp : ∀ x, x ≠ zero → lt (add one x) (exp x)
  ln_div_ge_atanhLo : ∀ (p q N : Nat) (hp : 0 < p) (_hq : 0 < q), q < p →
    let lo := atanhLoQ p q N (Nat.add_pos_left hp q)
    le (mul (ofNatAux zero one add lo.num) (inv (ofNatAux zero one add lo.den)))
       (ln (mul (ofNatAux zero one add p) (inv (ofNatAux zero one add q))))
  ln_div_le_atanhHi : ∀ (p q N : Nat) (hp : 0 < p) (hq : 0 < q), q < p →
    let hi := atanhHiQ p q N hp hq
    le (ln (mul (ofNatAux zero one add p) (inv (ofNatAux zero one add q))))
       (mul (ofNatAux zero one add hi.num) (inv (ofNatAux zero one add hi.den)))

def ofNatM {α : Type} (M : LogExpModel α) : Nat → α :=
  ofNatAux M.zero M.one M.add

def ofFracM {α : Type} (M : LogExpModel α) (a b : Nat) : α :=
  M.mul (ofNatM M a) (M.inv (ofNatM M b))

def wM {α : Type} (M : LogExpModel α) (x : α) : α :=
  M.mul (M.ln (M.ln x)) (M.inv (M.ln x))

section AlgebraHelpers
variable {α : Type} (M : LogExpModel α)

private theorem zero_addM (a : α) : M.add M.zero a = a := by
  rw [M.add_comm, M.add_zero]

private theorem neg_addM (a : α) : M.add (M.neg a) a = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem one_mulM (a : α) : M.mul M.one a = a := by
  rw [M.mul_comm, M.mul_one]

private theorem add_mulM (a b c : α) : M.mul (M.add a b) c = M.add (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm, M.mul_add, M.mul_comm c a, M.mul_comm c b]

private theorem mul_zeroM (a : α) : M.mul a M.zero = M.zero := by
  have h : M.add (M.mul a M.zero) (M.mul a M.zero) = M.mul a M.zero := by
    rw [← M.mul_add, M.add_zero]
  have h2 := congrArg (M.add (M.neg (M.mul a M.zero))) h
  rw [← M.add_assoc, neg_addM M, zero_addM M] at h2
  exact h2

private theorem mul_negM (a b : α) : M.mul a (M.neg b) = M.neg (M.mul a b) := by
  have h : M.add (M.mul a b) (M.mul a (M.neg b)) = M.zero := by
    rw [← M.mul_add, M.add_neg, mul_zeroM M]
  have h2 := congrArg (M.add (M.neg (M.mul a b))) h
  rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at h2
  exact h2

private theorem ne_zero_of_posM {a : α} (h : M.lt M.zero a) : a ≠ M.zero := by
  intro heq; rw [heq] at h; exact M.lt_irrefl _ h

private theorem inv_posM {a : α} (h : M.lt M.zero a) : M.lt M.zero (M.inv a) := by
  have ha_ne : a ≠ M.zero := ne_zero_of_posM M h
  rcases M.le_total M.zero (M.inv a) with hle | hge
  · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
    · exact hpos
    · have h1 := M.mul_inv a ha_ne
      rw [← heq, mul_zeroM M] at h1
      exact False.elim (M.lt_irrefl _ (h1 ▸ M.zero_lt_one))
  · have hm := M.mul_le_mul_of_nonneg_left a (M.inv a) M.zero (M.le_of_lt _ _ h) hge
    rw [M.mul_inv a ha_ne, mul_zeroM M] at hm
    exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ M.zero_lt_one hm))

private theorem mul_le_mul_of_nonneg_rightM {a b c : α} (hc : M.le M.zero c) (hab : M.le a b) :
    M.le (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left c a b hc hab

private theorem mul_lt_mul_of_pos_rightM {a b c : α} (hc : M.lt M.zero c) (hab : M.lt a b) :
    M.lt (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_lt_mul_of_pos_left c a b hc hab

private theorem ofNatM_add (a b : Nat) : ofNatM M (a + b) = M.add (ofNatM M a) (ofNatM M b) := by
  induction b with
  | zero => dsimp [ofNatM, ofNatAux]; rw [M.add_zero]
  | succ b ih =>
      show M.add (ofNatM M (a + b)) M.one = M.add (ofNatM M a) (M.add (ofNatM M b) M.one)
      rw [ih, M.add_assoc]

private theorem ofNatM_mul (a b : Nat) : ofNatM M (a * b) = M.mul (ofNatM M a) (ofNatM M b) := by
  induction b with
  | zero => show M.zero = M.mul (ofNatM M a) M.zero; rw [mul_zeroM M]
  | succ b ih =>
      rw [Nat.mul_succ, ofNatM_add M, ih]
      show M.add (M.mul (ofNatM M a) (ofNatM M b)) (ofNatM M a) =
        M.mul (ofNatM M a) (M.add (ofNatM M b) M.one)
      rw [M.mul_add, M.mul_one]

private theorem ofNatM_pos {n : Nat} (hn : 0 < n) : M.lt M.zero (ofNatM M n) := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simpa [ofNatM, ofNatAux, zero_addM M] using M.zero_lt_one
      | succ n =>
          have h1 := ih (Nat.succ_pos n)
          have h2 := M.add_lt_add_left (ofNatM M (n + 1)) M.zero M.one M.zero_lt_one
          rw [M.add_zero] at h2
          exact M.lt_trans _ _ _ h1 h2

private theorem ofNatM_le_ofNatM {a b : Nat} (h : a ≤ b) : M.le (ofNatM M a) (ofNatM M b) := by
  have hd : b = a + (b - a) := by omega
  rw [hd, ofNatM_add M]
  have hnn : M.le M.zero (ofNatM M (b - a)) := by
    cases Nat.eq_zero_or_pos (b - a) with
    | inl hz => rw [hz]; exact M.le_refl M.zero
    | inr hp => exact M.le_of_lt _ _ (ofNatM_pos M hp)
  have := M.add_le_add_left (ofNatM M a) M.zero (ofNatM M (b - a)) hnn
  rwa [M.add_zero] at this

private theorem ofNatM_lt_ofNatM {a b : Nat} (h : a < b) : M.lt (ofNatM M a) (ofNatM M b) := by
  have hd : b = a + (b - a) := by omega
  rw [hd, ofNatM_add M]
  have := M.add_lt_add_left (ofNatM M a) M.zero (ofNatM M (b - a)) (ofNatM_pos M (by omega))
  rwa [M.add_zero] at this

private theorem ofFracM_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : M.lt M.zero (ofFracM M a b) := by
  have h := M.mul_lt_mul_of_pos_left (ofNatM M a) M.zero (M.inv (ofNatM M b))
    (ofNatM_pos M ha) (inv_posM M (ofNatM_pos M hb))
  rwa [mul_zeroM M] at h

private theorem ofFracM_le_of_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (hcross : a * d ≤ c * b) : M.le (ofFracM M a b) (ofFracM M c d) := by
  have hb_pos := ofNatM_pos M hb
  have hd_pos := ofNatM_pos M hd
  have hbd_inv_pos := M.mul_lt_mul_of_pos_left (M.inv (ofNatM M b)) M.zero (M.inv (ofNatM M d))
    (inv_posM M hb_pos) (inv_posM M hd_pos)
  rw [mul_zeroM M] at hbd_inv_pos
  have hmul : M.le (ofNatM M (a * d)) (ofNatM M (c * b)) := ofNatM_le_ofNatM M hcross
  rw [ofNatM_mul M, ofNatM_mul M] at hmul
  have hstep := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hbd_inv_pos) hmul
  have hl : M.mul (M.mul (ofNatM M a) (ofNatM M d)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d))) =
      ofFracM M a b := by
    dsimp only [ofFracM]
    calc M.mul (M.mul (ofNatM M a) (ofNatM M d)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d)))
        = M.mul (M.mul (ofNatM M a) (M.inv (ofNatM M b))) (M.mul (ofNatM M d) (M.inv (ofNatM M d))) := by
            rw [M.mul_assoc, M.mul_assoc, ← M.mul_assoc (ofNatM M d),
                M.mul_comm (ofNatM M d) (M.inv (ofNatM M b)), M.mul_assoc (M.inv (ofNatM M b))]
      _ = M.mul (ofNatM M a) (M.inv (ofNatM M b)) := by
            rw [M.mul_inv _ (ne_zero_of_posM M hd_pos), M.mul_one]
  have hr : M.mul (M.mul (ofNatM M c) (ofNatM M b)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d))) =
      ofFracM M c d := by
    dsimp only [ofFracM]
    calc M.mul (M.mul (ofNatM M c) (ofNatM M b)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d)))
        = M.mul (M.mul (ofNatM M c) (M.inv (ofNatM M d))) (M.mul (ofNatM M b) (M.inv (ofNatM M b))) := by
            rw [M.mul_assoc (ofNatM M c), M.mul_assoc (ofNatM M c),
                ← M.mul_assoc (ofNatM M b), M.mul_comm (M.mul (ofNatM M b) (M.inv (ofNatM M b)))]
      _ = M.mul (ofNatM M c) (M.inv (ofNatM M d)) := by
            rw [M.mul_inv _ (ne_zero_of_posM M hb_pos), M.mul_one]
  rwa [hl, hr] at hstep

private theorem ofFracM_lt_of_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (hcross : a * d < c * b) : M.lt (ofFracM M a b) (ofFracM M c d) := by
  have hb_pos := ofNatM_pos M hb
  have hd_pos := ofNatM_pos M hd
  have hbd_inv_pos := M.mul_lt_mul_of_pos_left (M.inv (ofNatM M b)) M.zero (M.inv (ofNatM M d))
    (inv_posM M hb_pos) (inv_posM M hd_pos)
  rw [mul_zeroM M] at hbd_inv_pos
  have hmul : M.lt (ofNatM M (a * d)) (ofNatM M (c * b)) := ofNatM_lt_ofNatM M hcross
  rw [ofNatM_mul M, ofNatM_mul M] at hmul
  have hstep := mul_lt_mul_of_pos_rightM M hbd_inv_pos hmul
  have hl : M.mul (M.mul (ofNatM M a) (ofNatM M d)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d))) =
      ofFracM M a b := by
    dsimp only [ofFracM]
    calc M.mul (M.mul (ofNatM M a) (ofNatM M d)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d)))
        = M.mul (M.mul (ofNatM M a) (M.inv (ofNatM M b))) (M.mul (ofNatM M d) (M.inv (ofNatM M d))) := by
            rw [M.mul_assoc, M.mul_assoc, ← M.mul_assoc (ofNatM M d),
                M.mul_comm (ofNatM M d) (M.inv (ofNatM M b)), M.mul_assoc (M.inv (ofNatM M b))]
      _ = M.mul (ofNatM M a) (M.inv (ofNatM M b)) := by
            rw [M.mul_inv _ (ne_zero_of_posM M hd_pos), M.mul_one]
  have hr : M.mul (M.mul (ofNatM M c) (ofNatM M b)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d))) =
      ofFracM M c d := by
    dsimp only [ofFracM]
    calc M.mul (M.mul (ofNatM M c) (ofNatM M b)) (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M d)))
        = M.mul (M.mul (ofNatM M c) (M.inv (ofNatM M d))) (M.mul (ofNatM M b) (M.inv (ofNatM M b))) := by
            rw [M.mul_assoc (ofNatM M c), M.mul_assoc (ofNatM M c),
                ← M.mul_assoc (ofNatM M b), M.mul_comm (M.mul (ofNatM M b) (M.inv (ofNatM M b)))]
      _ = M.mul (ofNatM M c) (M.inv (ofNatM M d)) := by
            rw [M.mul_inv _ (ne_zero_of_posM M hb_pos), M.mul_one]
  rwa [hl, hr] at hstep

private theorem exp_lt_expM {x y : α} (h : M.lt x y) : M.lt (M.exp x) (M.exp y) := by
  have hd_pos : M.lt M.zero (M.add y (M.neg x)) := by
    have := M.add_lt_add_left (M.neg x) x y h
    rwa [neg_addM M, M.add_comm (M.neg x) y] at this
  have h1 : M.lt (M.add M.one (M.add y (M.neg x))) (M.exp (M.add y (M.neg x))) :=
    M.one_add_lt_exp _ (ne_zero_of_posM M hd_pos)
  have h2 : M.lt M.one (M.exp (M.add y (M.neg x))) := by
    have hgt : M.lt M.one (M.add M.one (M.add y (M.neg x))) := by
      have := M.add_lt_add_left M.one M.zero (M.add y (M.neg x)) hd_pos
      rwa [M.add_zero] at this
    exact M.lt_trans _ _ _ hgt h1
  have h3 := M.mul_lt_mul_of_pos_left (M.exp x) _ _ (M.exp_pos x) h2
  rw [M.mul_one, ← M.exp_add, show M.add x (M.add y (M.neg x)) = y by
    rw [M.add_comm y (M.neg x), ← M.add_assoc, M.add_neg, zero_addM M]] at h3
  exact h3

private theorem ln_lt_lnM {x y : α} (hx : M.lt M.zero x) (hy : M.lt M.zero y) (hxy : M.lt x y) :
    M.lt (M.ln x) (M.ln y) := by
  rcases M.le_total (M.ln y) (M.ln x) with hle | hge
  · exfalso
    rcases M.lt_or_eq_of_le _ _ hle with hlt | heq
    · have := exp_lt_expM M hlt
      rw [M.exp_ln y hy, M.exp_ln x hx] at this
      exact M.lt_irrefl _ (M.lt_trans _ _ _ hxy this)
    · have := congrArg M.exp heq
      rw [M.exp_ln y hy, M.exp_ln x hx] at this
      exact M.lt_irrefl _ (this ▸ hxy)
  · rcases M.lt_or_eq_of_le _ _ hge with hlt | heq
    · exact hlt
    · exfalso
      have := congrArg M.exp heq
      rw [M.exp_ln x hx, M.exp_ln y hy] at this
      exact M.lt_irrefl _ (this ▸ hxy)

private theorem ln_le_lnM {x y : α} (hx : M.lt M.zero x) (hy : M.lt M.zero y) (hxy : M.le x y) :
    M.le (M.ln x) (M.ln y) := by
  rcases M.lt_or_eq_of_le _ _ hxy with hlt | heq
  · exact M.le_of_lt _ _ (ln_lt_lnM M hx hy hlt)
  · rw [heq]; exact M.le_refl _

private theorem ln_mulM {x y : α} (hx : M.lt M.zero x) (hy : M.lt M.zero y) :
    M.ln (M.mul x y) = M.add (M.ln x) (M.ln y) := by
  have h := congrArg M.ln (M.exp_add (M.ln x) (M.ln y))
  rw [M.ln_exp, M.exp_ln x hx, M.exp_ln y hy] at h
  exact h.symm

private theorem ln_invM {x : α} (hx : M.lt M.zero x) : M.ln (M.inv x) = M.neg (M.ln x) := by
  have h0 : M.ln (M.mul x (M.inv x)) = M.zero := by
    rw [M.mul_inv x (ne_zero_of_posM M hx)]
    have h := congrArg M.ln M.exp_zero
    rw [M.ln_exp] at h; exact h.symm
  rw [ln_mulM M hx (inv_posM M hx)] at h0
  have h2 := congrArg (M.add (M.neg (M.ln x))) h0
  rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at h2
  exact h2

private theorem ln_div_eq_subM {x y : α} (hx : M.lt M.zero x) (hy : M.lt M.zero y) :
    M.ln (M.mul x (M.inv y)) = M.add (M.ln x) (M.neg (M.ln y)) := by
  rw [ln_mulM M hx (inv_posM M hy), ln_invM M hy]

/-- Elementary zero-calculus monotonicity of `f(t) = ln t / t`:
strictly decreasing on `[e, +infinity)` and strictly increasing on `(0, e]`. -/
private theorem ln_div_self_strict_anti {a b : α}
    (ha : M.le (M.exp M.one) a) (hab : M.lt a b) :
    M.lt (M.mul (M.ln b) (M.inv b)) (M.mul (M.ln a) (M.inv a)) := by
  have ha_pos : M.lt M.zero a := M.lt_of_lt_of_le _ _ _ (M.exp_pos M.one) ha
  have hb_pos : M.lt M.zero b := M.lt_trans _ _ _ ha_pos hab
  have hlna_ge1 : M.le M.one (M.ln a) := by
    have := ln_le_lnM M (M.exp_pos M.one) ha_pos ha
    rwa [M.ln_exp] at this
  have ht_gt1 : M.lt M.one (M.mul b (M.inv a)) := by
    have h := mul_lt_mul_of_pos_rightM M (inv_posM M ha_pos) hab
    rwa [M.mul_inv a (ne_zero_of_posM M ha_pos)] at h
  have hd_pos : M.lt M.zero (M.add (M.mul b (M.inv a)) (M.neg M.one)) := by
    have := M.add_lt_add_left (M.neg M.one) M.one (M.mul b (M.inv a)) ht_gt1
    rwa [neg_addM M, M.add_comm (M.neg M.one)] at this
  have hlog_lt : M.lt (M.ln (M.mul b (M.inv a))) (M.add (M.mul b (M.inv a)) (M.neg M.one)) := by
    have hexp := M.one_add_lt_exp (M.ln (M.mul b (M.inv a))) (by
      intro hz
      have h1 := congrArg M.exp hz
      rw [M.exp_ln _ (M.lt_trans _ _ _ M.zero_lt_one ht_gt1), M.exp_zero] at h1
      exact M.lt_irrefl _ (h1 ▸ ht_gt1))
    rw [M.exp_ln _ (M.lt_trans _ _ _ M.zero_lt_one ht_gt1)] at hexp
    have h2 := M.add_lt_add_left (M.neg M.one) _ _ hexp
    rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_comm (M.neg M.one)] at h2
    exact h2
  have hln_b_lt : M.lt (M.mul (M.ln b) a) (M.mul (M.ln a) b) := by
    have hlog_sub : M.ln (M.mul b (M.inv a)) = M.add (M.ln b) (M.neg (M.ln a)) :=
      ln_div_eq_subM M hb_pos ha_pos
    rw [hlog_sub] at hlog_lt
    have hmul_a := mul_lt_mul_of_pos_rightM M ha_pos hlog_lt
    rw [add_mulM M, add_mulM M, M.mul_assoc b (M.inv a) a,
        M.mul_comm (M.inv a) a, M.mul_inv a (ne_zero_of_posM M ha_pos), M.mul_one,
        show M.mul (M.neg M.one) a = M.neg a by
          rw [M.mul_comm, mul_negM M, M.mul_one]] at hmul_a
    have hba_pos : M.lt M.zero (M.add b (M.neg a)) := by
      have := M.add_lt_add_left (M.neg a) a b hab
      rwa [neg_addM M, M.add_comm (M.neg a) b] at this
    have hstep := M.mul_le_mul_of_nonneg_left (M.add b (M.neg a)) M.one (M.ln a)
      (M.le_of_lt _ _ hba_pos) hlna_ge1
    rw [M.mul_one, M.mul_comm (M.add b (M.neg a)) (M.ln a)] at hstep
    have htrans := M.lt_of_lt_of_le _ _ _ hmul_a hstep
    have hadd := M.add_lt_add_left (M.mul (M.ln a) a) _ _ htrans
    have hl : M.add (M.mul (M.ln a) a) (M.add (M.mul (M.ln b) a) (M.mul (M.neg (M.ln a)) a)) =
        M.mul (M.ln b) a := by
      rw [M.add_comm (M.mul (M.ln b) a), ← M.add_assoc, ← add_mulM M,
          M.add_neg, M.mul_comm, mul_zeroM M, zero_addM M]
    have hr : M.add (M.mul (M.ln a) a) (M.mul (M.ln a) (M.add b (M.neg a))) =
        M.mul (M.ln a) b := by
      rw [← M.mul_add, M.add_comm b (M.neg a), ← M.add_assoc, M.add_neg, zero_addM M]
    rwa [hl, hr] at hadd
  have hinv_ab_pos := M.mul_lt_mul_of_pos_left (M.inv a) M.zero (M.inv b)
    (inv_posM M ha_pos) (inv_posM M hb_pos)
  rw [mul_zeroM M] at hinv_ab_pos
  have hres := mul_lt_mul_of_pos_rightM M hinv_ab_pos hln_b_lt
  have hl : M.mul (M.mul (M.ln b) a) (M.mul (M.inv a) (M.inv b)) = M.mul (M.ln b) (M.inv b) := by
    rw [M.mul_assoc, ← M.mul_assoc a, M.mul_inv a (ne_zero_of_posM M ha_pos), one_mulM M]
  have hr : M.mul (M.mul (M.ln a) b) (M.mul (M.inv a) (M.inv b)) = M.mul (M.ln a) (M.inv a) := by
    rw [M.mul_assoc, M.mul_comm (M.inv a) (M.inv b), ← M.mul_assoc b,
        M.mul_inv b (ne_zero_of_posM M hb_pos), one_mulM M]
  rwa [hl, hr] at hres

private theorem ln_div_self_strict_mono {a b : α}
    (ha : M.lt M.zero a) (hb : M.le b (M.exp M.one)) (hab : M.lt a b) :
    M.lt (M.mul (M.ln a) (M.inv a)) (M.mul (M.ln b) (M.inv b)) := by
  have hb_pos : M.lt M.zero b := M.lt_trans _ _ _ ha hab
  have hlnb_le1 : M.le (M.ln b) M.one := by
    have := ln_le_lnM M hb_pos (M.exp_pos M.one) hb
    rwa [M.ln_exp] at this
  have ht_lt1 : M.lt (M.mul a (M.inv b)) M.one := by
    have h := mul_lt_mul_of_pos_rightM M (inv_posM M hb_pos) hab
    rwa [M.mul_inv b (ne_zero_of_posM M hb_pos)] at h
  have ht_pos : M.lt M.zero (M.mul a (M.inv b)) := by
    have h := mul_lt_mul_of_pos_rightM M (inv_posM M hb_pos) ha
    rwa [M.mul_comm M.zero, mul_zeroM M] at h
  have hlog_lt : M.lt (M.ln (M.mul a (M.inv b))) (M.add (M.mul a (M.inv b)) (M.neg M.one)) := by
    have hexp := M.one_add_lt_exp (M.ln (M.mul a (M.inv b))) (by
      intro hz
      have h1 := congrArg M.exp hz
      rw [M.exp_ln _ ht_pos, M.exp_zero] at h1
      exact M.lt_irrefl _ (h1 ▸ ht_lt1))
    rw [M.exp_ln _ ht_pos] at hexp
    have h2 := M.add_lt_add_left (M.neg M.one) _ _ hexp
    rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_comm (M.neg M.one)] at h2
    exact h2
  have hln_a_lt : M.lt (M.mul (M.ln a) b) (M.mul (M.ln b) a) := by
    rw [ln_div_eq_subM M ha hb_pos] at hlog_lt
    have hmul_b := mul_lt_mul_of_pos_rightM M hb_pos hlog_lt
    rw [add_mulM M, add_mulM M, M.mul_assoc a (M.inv b) b,
        M.mul_comm (M.inv b) b, M.mul_inv b (ne_zero_of_posM M hb_pos), M.mul_one,
        show M.mul (M.neg M.one) b = M.neg b by
          rw [M.mul_comm, mul_negM M, M.mul_one]] at hmul_b
    have hba_pos : M.lt M.zero (M.add b (M.neg a)) := by
      have := M.add_lt_add_left (M.neg a) a b hab
      rwa [neg_addM M, M.add_comm (M.neg a) b] at this
    have hstep : M.le (M.add a (M.neg b)) (M.mul (M.ln b) (M.add a (M.neg b))) := by
      have hm := M.mul_le_mul_of_nonneg_left (M.add b (M.neg a)) (M.ln b) M.one
        (M.le_of_lt _ _ hba_pos) hlnb_le1
      rw [M.mul_one] at hm
      have hneg_eq : M.add a (M.neg b) = M.neg (M.add b (M.neg a)) := by
        have hsum : M.add (M.add b (M.neg a)) (M.add a (M.neg b)) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg a), neg_addM M, zero_addM M, M.add_neg]
        have h2 := congrArg (M.add (M.neg (M.add b (M.neg a)))) hsum
        rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at h2
        exact h2
      rw [hneg_eq, mul_negM M]
      have h3 := M.add_le_add_left (M.neg (M.add b (M.neg a)))
        (M.mul (M.add b (M.neg a)) (M.ln b)) (M.add b (M.neg a)) hm
      rw [neg_addM M] at h3
      have h4 := M.add_le_add_left (M.neg (M.mul (M.add b (M.neg a)) (M.ln b))) _ _ h3
      rw [M.add_zero, M.add_comm (M.neg (M.add b (M.neg a))),
          ← M.add_assoc, neg_addM M, zero_addM M, M.mul_comm] at h4
      exact h4
    have htrans := M.lt_of_lt_of_le _ _ _ hmul_b hstep
    have hadd := M.add_lt_add_left (M.mul (M.ln b) b) _ _ htrans
    have hl : M.add (M.mul (M.ln b) b) (M.add (M.mul (M.ln a) b) (M.mul (M.neg (M.ln b)) b)) =
        M.mul (M.ln a) b := by
      rw [M.add_comm (M.mul (M.ln a) b), ← M.add_assoc, ← add_mulM M,
          M.add_neg, M.mul_comm, mul_zeroM M, zero_addM M]
    have hr : M.add (M.mul (M.ln b) b) (M.mul (M.ln b) (M.add a (M.neg b))) =
        M.mul (M.ln b) a := by
      rw [← M.mul_add, M.add_comm a (M.neg b), ← M.add_assoc, M.add_neg, zero_addM M]
    rwa [hl, hr] at hadd
  have hinv_ab_pos := M.mul_lt_mul_of_pos_left (M.inv a) M.zero (M.inv b)
    (inv_posM M ha) (inv_posM M hb_pos)
  rw [mul_zeroM M] at hinv_ab_pos
  have hres := mul_lt_mul_of_pos_rightM M hinv_ab_pos hln_a_lt
  have hl : M.mul (M.mul (M.ln a) b) (M.mul (M.inv a) (M.inv b)) = M.mul (M.ln a) (M.inv a) := by
    rw [M.mul_assoc, M.mul_comm (M.inv a) (M.inv b), ← M.mul_assoc b,
        M.mul_inv b (ne_zero_of_posM M hb_pos), one_mulM M]
  have hr : M.mul (M.mul (M.ln b) a) (M.mul (M.inv a) (M.inv b)) = M.mul (M.ln b) (M.inv b) := by
    rw [M.mul_assoc, ← M.mul_assoc a, M.mul_inv a (ne_zero_of_posM M ha), one_mulM M]
  rwa [hl, hr] at hres

/-- `wM` is unimodal: for any `3 <= a <= x <= b` with `b > e^e`, `min(wM a, wM b) <= wM x`. -/
theorem wM_ge_min_endpoints {a x b : α}
    (ha_gt1 : M.lt M.one a) (hax : M.le a x) (hxb : M.le x b) :
    M.le (wM M a) (wM M x) ∨ M.le (wM M b) (wM M x) := by
  have ha_pos : M.lt M.zero a := M.lt_trans _ _ _ M.zero_lt_one ha_gt1
  have hx_pos : M.lt M.zero x := M.lt_of_lt_of_le _ _ _ ha_pos hax
  have hb_pos : M.lt M.zero b := M.lt_of_lt_of_le _ _ _ hx_pos hxb
  have h1_ln : M.lt M.zero (M.ln a) := by
    have := ln_lt_lnM M M.zero_lt_one ha_pos ha_gt1
    have hln1 : M.ln M.one = M.zero := by
      have h := congrArg M.ln M.exp_zero; rw [M.ln_exp] at h; exact h.symm
    rwa [hln1] at this
  rcases M.le_total (M.ln x) (M.exp M.one) with hle_ee | hge_ee
  · left
    rcases M.lt_or_eq_of_le _ _ hax with hlt | heq
    · exact M.le_of_lt _ _ (ln_div_self_strict_mono M h1_ln hle_ee (ln_lt_lnM M ha_pos hx_pos hlt))
    · rw [heq]; exact M.le_refl _
  · right
    rcases M.lt_or_eq_of_le _ _ hxb with hlt | heq
    · exact M.le_of_lt _ _ (ln_div_self_strict_anti M hge_ee (ln_lt_lnM M hx_pos hb_pos hlt))
    · rw [heq]; exact M.le_refl _

end AlgebraHelpers

/-! ### Kernel-checked rational bounds for `ln 2`, `ln 3`, `w 4`, `w 6`, `w 432`, `w 62208` -/

private theorem ln_div_ge_cross {α : Type} (M : LogExpModel α)
    (p q N a b : Nat) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hb : 0 < b)
    (hcross : a * (atanhLoQ p q N (Nat.add_pos_left hp q)).den ≤
              (atanhLoQ p q N (Nat.add_pos_left hp q)).num * b) :
    M.le (ofFracM M a b) (M.ln (ofFracM M p q)) :=
  M.le_trans _ _ _ (ofFracM_le_of_cross M hb (atanhLoQ p q N _).hden hcross)
    (M.ln_div_ge_atanhLo p q N hp hq hqp)

private theorem ln_div_le_cross {α : Type} (M : LogExpModel α)
    (p q N a b : Nat) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hb : 0 < b)
    (hcross : (atanhHiQ p q N hp hq).num * b ≤ a * (atanhHiQ p q N hp hq).den) :
    M.le (M.ln (ofFracM M p q)) (ofFracM M a b) :=
  M.le_trans _ _ _ (M.ln_div_le_atanhHi p q N hp hq hqp)
    (ofFracM_le_of_cross M (atanhHiQ p q N hp hq).hden hb hcross)

private theorem ln2_bounds {α : Type} (M : LogExpModel α) :
    M.le (ofFracM M 693147 1000000) (M.ln (ofNatM M 2)) ∧
    M.le (M.ln (ofNatM M 2)) (ofFracM M 693149 1000000) := by
  have h2_eq : ofNatM M 2 = M.mul (ofFracM M 4 3) (ofFracM M 3 2) := by
    dsimp only [ofFracM]
    calc ofNatM M 2
        = M.mul (ofNatM M 2) M.one := (M.mul_one _).symm
      _ = M.mul (ofNatM M 2) (M.mul (ofNatM M 2) (M.inv (ofNatM M 2))) := by
            rw [M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide)))]
      _ = M.mul (ofNatM M 4) (M.inv (ofNatM M 2)) := by
            rw [← M.mul_assoc, ← ofNatM_mul M]
      _ = M.mul (M.mul (ofNatM M 4) (M.inv (ofNatM M 2)))
            (M.mul (ofNatM M 3) (M.inv (ofNatM M 3))) := by
            rw [M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide))), M.mul_one]
      _ = M.mul (M.mul (ofNatM M 4) (M.inv (ofNatM M 3)))
            (M.mul (ofNatM M 3) (M.inv (ofNatM M 2))) := by
            rw [M.mul_assoc (ofNatM M 4), M.mul_assoc (ofNatM M 4),
                ← M.mul_assoc (M.inv (ofNatM M 2)),
                M.mul_comm (M.inv (ofNatM M 2)) (ofNatM M 3),
                M.mul_assoc (ofNatM M 3),
                M.mul_comm (M.inv (ofNatM M 2)) (M.inv (ofNatM M 3)),
                ← M.mul_assoc (ofNatM M 3), M.mul_comm (ofNatM M 3) (M.inv (ofNatM M 3)),
                M.mul_assoc (M.inv (ofNatM M 3))]
  have hln2_eq : M.ln (ofNatM M 2) = M.add (M.ln (ofFracM M 4 3)) (M.ln (ofFracM M 3 2)) := by
    rw [h2_eq, ln_mulM M (ofFracM_pos M (by decide) (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have h43_lo : M.le (ofFracM M 287682 1000000) (M.ln (ofFracM M 4 3)) :=
    ln_div_ge_cross M 4 3 4 287682 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h43_hi : M.le (M.ln (ofFracM M 4 3)) (ofFracM M 287683 1000000) :=
    ln_div_le_cross M 4 3 4 287683 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32_lo : M.le (ofFracM M 405465 1000000) (M.ln (ofFracM M 3 2)) :=
    ln_div_ge_cross M 3 2 4 405465 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32_hi : M.le (M.ln (ofFracM M 3 2)) (ofFracM M 405466 1000000) :=
    ln_div_le_cross M 3 2 4 405466 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor
  · rw [hln2_eq]
    have hadd := M.add_le_add_left (ofFracM M 287682 1000000) _ _ h32_lo
    have hadd2 := M.add_le_add_left (M.ln (ofFracM M 3 2)) _ _ h43_lo
    have hsum : M.add (ofFracM M 287682 1000000) (ofFracM M 405465 1000000) = ofFracM M 693147 1000000 := by
      dsimp only [ofFracM]; rw [← add_mulM M, ← ofNatM_add M]
    rw [← hsum]
    exact M.le_trans _ _ _ hadd (by
      rw [M.add_comm (ofFracM M 287682 1000000), M.add_comm (M.ln (ofFracM M 4 3))]
      exact hadd2)
  · rw [hln2_eq]
    have hadd := M.add_le_add_left (M.ln (ofFracM M 4 3)) _ _ h32_hi
    have hadd2 := M.add_le_add_left (ofFracM M 405466 1000000) _ _ h43_hi
    have hsum : M.add (ofFracM M 287683 1000000) (ofFracM M 405466 1000000) = ofFracM M 693149 1000000 := by
      dsimp only [ofFracM]; rw [← add_mulM M, ← ofNatM_add M]
    rw [← hsum]
    exact M.le_trans _ _ _ hadd (by rw [M.add_comm, M.add_comm (ofFracM M 287683 1000000)]; exact hadd2)

private theorem ln3_bounds {α : Type} (M : LogExpModel α) :
    M.le (ofFracM M 1098611 1000000) (M.ln (ofNatM M 3)) ∧
    M.le (M.ln (ofNatM M 3)) (ofFracM M 1098615 1000000) := by
  have ⟨h2lo, h2hi⟩ := ln2_bounds M
  have h3_eq : ofNatM M 3 = M.mul (ofNatM M 2) (ofFracM M 3 2) := by
    dsimp only [ofFracM]
    calc ofNatM M 3
        = M.mul (ofNatM M 3) M.one := (M.mul_one _).symm
      _ = M.mul (ofNatM M 3) (M.mul (ofNatM M 2) (M.inv (ofNatM M 2))) := by
            rw [M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide)))]
      _ = M.mul (ofNatM M 2) (M.mul (ofNatM M 3) (M.inv (ofNatM M 2))) := by
            rw [← M.mul_assoc, M.mul_comm (ofNatM M 3) (ofNatM M 2), M.mul_assoc]
  have hln3_eq : M.ln (ofNatM M 3) = M.add (M.ln (ofNatM M 2)) (M.ln (ofFracM M 3 2)) := by
    rw [h3_eq, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have h32_lo : M.le (ofFracM M 405465 1000000) (M.ln (ofFracM M 3 2)) :=
    ln_div_ge_cross M 3 2 4 405465 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32_hi : M.le (M.ln (ofFracM M 3 2)) (ofFracM M 405466 1000000) :=
    ln_div_le_cross M 3 2 4 405466 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor
  · rw [hln3_eq]
    have hsum : M.add (ofFracM M 693147 1000000) (ofFracM M 405465 1000000) = ofFracM M 1098612 1000000 := by
      dsimp only [ofFracM]; rw [← add_mulM M, ← ofNatM_add M]
    have hle1 : M.le (ofFracM M 1098612 1000000) (M.add (M.ln (ofNatM M 2)) (M.ln (ofFracM M 3 2))) := by
      rw [← hsum]
      exact M.le_trans _ _ _ (M.add_le_add_left _ _ _ h32_lo) (by
        rw [M.add_comm (ofFracM M 693147 1000000), M.add_comm (M.ln (ofNatM M 2))]
        exact M.add_le_add_left _ _ _ h2lo)
    exact M.le_trans _ _ _ (ofFracM_le_of_cross M (by decide) (by decide) (by decide)) hle1
  · rw [hln3_eq]
    have hsum : M.add (ofFracM M 693149 1000000) (ofFracM M 405466 1000000) = ofFracM M 1098615 1000000 := by
      dsimp only [ofFracM]; rw [← add_mulM M, ← ofNatM_add M]
    rw [← hsum]
    exact M.le_trans _ _ _ (M.add_le_add_left _ _ _ h32_hi)
      (by rw [M.add_comm, M.add_comm (ofFracM M 693149 1000000)]; exact M.add_le_add_left _ _ _ h2hi)

/-! ### Compact ordered-field helpers -/

private theorem inv_mul_eqM {α : Type} (M : LogExpModel α) {x y : α}
    (hx : M.lt M.zero x) (hy : M.lt M.zero y) :
    M.inv (M.mul x y) = M.mul (M.inv x) (M.inv y) := by
  have hxy : M.lt M.zero (M.mul x y) := by
    have := M.mul_lt_mul_of_pos_left x M.zero y hx hy; rwa [mul_zeroM M] at this
  have hchk : M.mul (M.mul x y) (M.mul (M.inv x) (M.inv y)) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc y, M.mul_comm y (M.inv x), M.mul_assoc (M.inv x),
        M.mul_inv y (ne_zero_of_posM M hy), M.mul_one, M.mul_inv x (ne_zero_of_posM M hx)]
  have h2 := congrArg (M.mul (M.inv (M.mul x y))) hchk
  rw [← M.mul_assoc, M.mul_comm (M.inv (M.mul x y)) (M.mul x y),
      M.mul_inv _ (ne_zero_of_posM M hxy), one_mulM M, M.mul_one] at h2
  exact h2.symm

private theorem add_le_addM {α : Type} (M : LogExpModel α) {a b c d : α}
    (hab : M.le a b) (hcd : M.le c d) : M.le (M.add a c) (M.add b d) := by
  have h1 := M.add_le_add_left a c d hcd
  have h2 := M.add_le_add_left d a b hab
  rw [M.add_comm d a, M.add_comm d b] at h2
  exact M.le_trans _ _ _ h1 h2

private theorem inv_ofFracM_eq {α : Type} (M : LogExpModel α) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    M.inv (ofFracM M a b) = ofFracM M b a := by
  dsimp only [ofFracM]
  have hap := ofNatM_pos M ha
  have hbp := ofNatM_pos M hb
  have hchk : M.mul (M.mul (ofNatM M a) (M.inv (ofNatM M b)))
      (M.mul (ofNatM M b) (M.inv (ofNatM M a))) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc (M.inv (ofNatM M b)), M.mul_comm (M.inv (ofNatM M b)) (ofNatM M b),
        M.mul_inv _ (ne_zero_of_posM M hbp), one_mulM M, M.mul_inv _ (ne_zero_of_posM M hap)]
  have h2 := congrArg (M.mul (M.inv (M.mul (ofNatM M a) (M.inv (ofNatM M b))))) hchk
  have hpos_f : M.lt M.zero (M.mul (ofNatM M a) (M.inv (ofNatM M b))) := ofFracM_pos M ha hb
  rw [← M.mul_assoc, M.mul_comm (M.inv _) (M.mul (ofNatM M a) _),
      M.mul_inv _ (ne_zero_of_posM M hpos_f), one_mulM M, M.mul_one] at h2
  exact h2.symm

private theorem inv_le_invM {α : Type} (M : LogExpModel α) {x y : α}
    (hx : M.lt M.zero x) (hxy : M.le x y) : M.le (M.inv y) (M.inv x) := by
  have hy : M.lt M.zero y := M.lt_of_lt_of_le _ _ _ hx hxy
  have hc_pos : M.lt M.zero (M.mul (M.inv y) (M.inv x)) := by
    have := M.mul_lt_mul_of_pos_left (M.inv y) M.zero (M.inv x) (inv_posM M hy) (inv_posM M hx)
    rwa [mul_zeroM M] at this
  have h := M.mul_le_mul_of_nonneg_left _ x y (M.le_of_lt _ _ hc_pos) hxy
  have hl : M.mul (M.mul (M.inv y) (M.inv x)) x = M.inv y := by
    rw [M.mul_assoc, M.mul_comm (M.inv x) x, M.mul_inv x (ne_zero_of_posM M hx), M.mul_one]
  have hr : M.mul (M.mul (M.inv y) (M.inv x)) y = M.inv x := by
    rw [M.mul_comm (M.inv y) (M.inv x), M.mul_assoc, M.mul_comm (M.inv y) y,
        M.mul_inv y (ne_zero_of_posM M hy), M.mul_one]
  rwa [hl, hr] at h

private theorem add_ofFracM_same {α : Type} (M : LogExpModel α) (a c d : Nat) :
    M.add (ofFracM M a d) (ofFracM M c d) = ofFracM M (a + c) d := by
  dsimp only [ofFracM]; rw [← add_mulM M, ← ofNatM_add M]

private theorem mul_nat_ofFracM {α : Type} (M : LogExpModel α) (m a d : Nat) :
    M.mul (ofNatM M m) (ofFracM M a d) = ofFracM M (m * a) d := by
  dsimp only [ofFracM]; rw [← M.mul_assoc, ← ofNatM_mul M]

private theorem mul_ofFracM_div {α : Type} (M : LogExpModel α)
    {m a b c d : Nat} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    M.mul (ofNatM M m) (M.mul (ofFracM M a b) (M.inv (ofFracM M c d))) =
    ofFracM M (m * a * d) (b * c) := by
  rw [inv_ofFracM_eq M hc hd]
  dsimp only [ofFracM]
  rw [ofNatM_mul M, ofNatM_mul M, ofNatM_mul M,
      inv_mul_eqM M (ofNatM_pos M hb) (ofNatM_pos M hc)]
  calc M.mul (ofNatM M m) (M.mul (M.mul (ofNatM M a) (M.inv (ofNatM M b)))
                                 (M.mul (ofNatM M d) (M.inv (ofNatM M c))))
      = M.mul (ofNatM M m) (M.mul (ofNatM M a)
              (M.mul (M.inv (ofNatM M b)) (M.mul (ofNatM M d) (M.inv (ofNatM M c))))) := by
          rw [M.mul_assoc (ofNatM M a)]
    _ = M.mul (M.mul (ofNatM M m) (ofNatM M a))
              (M.mul (M.inv (ofNatM M b)) (M.mul (ofNatM M d) (M.inv (ofNatM M c)))) := by
          rw [← M.mul_assoc]
    _ = M.mul (M.mul (M.mul (ofNatM M m) (ofNatM M a)) (ofNatM M d))
              (M.mul (M.inv (ofNatM M b)) (M.inv (ofNatM M c))) := by
          rw [← M.mul_assoc (M.inv (ofNatM M b)), M.mul_comm (M.inv (ofNatM M b)) (ofNatM M d),
              M.mul_assoc (ofNatM M d), ← M.mul_assoc]

private theorem w_lb_of_bounds {α : Type} (M : LogExpModel α)
    {m x a b c d p q : Nat}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hq : 0 < q) (ha : 0 < a)
    (hll : M.le (ofFracM M a b) (M.ln (M.ln (ofNatM M x))))
    (hL : M.le (M.ln (ofNatM M x)) (ofFracM M c d))
    (hLpos : M.lt M.zero (M.ln (ofNatM M x)))
    (hcross : p * (b * c) < (m * a * d) * q) :
    M.lt (ofFracM M p q) (M.mul (ofNatM M m) (wM M (ofNatM M x))) := by
  have hinv := inv_le_invM M hLpos hL
  have h1 := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ (inv_posM M (ofFracM_pos M hc hd))) hll
  have h2 := M.mul_le_mul_of_nonneg_left (M.ln (M.ln (ofNatM M x))) _ _
    (M.le_of_lt _ _ (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M ha hb) hll)) hinv
  have hw : M.le (M.mul (ofFracM M a b) (M.inv (ofFracM M c d))) (wM M (ofNatM M x)) :=
    M.le_trans _ _ _ h1 h2
  have hrat : M.lt (ofFracM M p q) (M.mul (ofNatM M m) (M.mul (ofFracM M a b) (M.inv (ofFracM M c d)))) := by
    rw [mul_ofFracM_div M hb hc hd]
    exact ofFracM_lt_of_cross M hq (Nat.mul_pos hb hc) hcross
  have hm_nn : M.le M.zero (ofNatM M m) := by
    cases Nat.eq_zero_or_pos m with
    | inl hz => rw [hz]; exact M.le_refl _
    | inr hp => exact M.le_of_lt _ _ (ofNatM_pos M hp)
  exact M.lt_of_lt_of_le _ _ _ hrat (M.mul_le_mul_of_nonneg_left _ _ _ hm_nn hw)

private theorem ln_two_pow_three_pow {α : Type} (M : LogExpModel α) (a b : Nat) :
    M.ln (ofNatM M (2 ^ a * 3 ^ b)) =
    M.add (M.mul (ofNatM M a) (M.ln (ofNatM M 2))) (M.mul (ofNatM M b) (M.ln (ofNatM M 3))) := by
  have hpow : ∀ (base exp : Nat), 0 < base →
      M.ln (ofNatM M (base ^ exp)) = M.mul (ofNatM M exp) (M.ln (ofNatM M base)) := by
    intro base exp hpos
    induction exp with
    | zero =>
        rw [Nat.pow_zero]
        show M.ln (M.add M.zero M.one) = M.mul M.zero (M.ln (ofNatM M base))
        rw [zero_addM M]
        have h0 := congrArg M.ln M.exp_zero
        rw [M.ln_exp] at h0
        rw [← h0, M.mul_comm, mul_zeroM M]
    | succ exp ih =>
        rw [Nat.pow_succ, ofNatM_mul M,
            ln_mulM M (ofNatM_pos M (Nat.pow_pos hpos)) (ofNatM_pos M hpos), ih]
        change M.add (M.mul (ofNatM M exp) (M.ln (ofNatM M base))) (M.ln (ofNatM M base)) =
          M.mul (M.add (ofNatM M exp) M.one) (M.ln (ofNatM M base))
        rw [add_mulM M, M.mul_comm, one_mulM M]
  rw [ofNatM_mul M, ln_mulM M (ofNatM_pos M (Nat.pow_pos (by decide)))
      (ofNatM_pos M (Nat.pow_pos (by decide))),
      hpow 2 a (by decide), hpow 3 b (by decide)]

private theorem ln6_lo {α : Type} (M : LogExpModel α) :
    M.le (ofFracM M 1791758 1000000) (M.ln (ofNatM M 6)) := by
  have ⟨h2lo, _⟩ := ln2_bounds M
  have ⟨h3lo, _⟩ := ln3_bounds M
  have h6 : M.ln (ofNatM M 6) = M.add (M.ln (ofNatM M 2)) (M.ln (ofNatM M 3)) := by
    rw [show (6 : Nat) = 2 * 3 by decide, ofNatM_mul M,
        ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
  rw [h6, ← add_ofFracM_same M 693147 1098611 1000000]
  exact add_le_addM M h2lo h3lo

/-- Theorem 1 (analytic): . -/
theorem five_w_432_gt_1485 {α : Type} (M : LogExpModel α) :
    M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M 5) (wM M (ofNatM M 432))) := by
  have ⟨h2lo, h2hi⟩ := ln2_bounds M
  have ⟨h3lo, h3hi⟩ := ln3_bounds M
  have h432_eq : M.ln (ofNatM M 432) =
      M.add (M.mul (ofNatM M 4) (M.ln (ofNatM M 2))) (M.mul (ofNatM M 3) (M.ln (ofNatM M 3))) := by
    simpa using ln_two_pow_three_pow M 4 3
  have hL_lo : M.le (ofFracM M 6068 1000) (M.ln (ofNatM M 432)) := by
    rw [h432_eq]
    have h4 := M.mul_le_mul_of_nonneg_left (ofNatM M 4) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2lo
    have h3 := M.mul_le_mul_of_nonneg_left (ofNatM M 3) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h3lo
    have hadd := add_le_addM M h4 h3
    rw [mul_nat_ofFracM M, mul_nat_ofFracM M, add_ofFracM_same M] at hadd
    exact M.le_trans _ _ _ (ofFracM_le_of_cross M (c := 4 * 693147 + 3 * 1098611) (b := 1000) (d := 1000000) (by decide) (by decide) (by decide)) hadd
  have hL_hi : M.le (M.ln (ofNatM M 432)) (ofFracM M 6069 1000) := by
    rw [h432_eq]
    have h4 := M.mul_le_mul_of_nonneg_left (ofNatM M 4) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2hi
    have h3 := M.mul_le_mul_of_nonneg_left (ofNatM M 3) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h3hi
    have hadd := add_le_addM M h4 h3
    rw [mul_nat_ofFracM M, mul_nat_ofFracM M, add_ofFracM_same M] at hadd
    exact M.le_trans _ _ _ hadd (ofFracM_le_of_cross M (by decide) (by decide) (by decide))
  have hll_lo : M.le (ofFracM M 1803027 1000000) (M.ln (M.ln (ofNatM M 432))) := by
    have h1 := ln_le_lnM M (ofFracM_pos M (by decide) (by decide))
      (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) hL_lo
    have hfrac : ofFracM M 6068 1000 = M.mul (ofNatM M 6) (ofFracM M 6068 6000) := by
      dsimp only [ofFracM]
      rw [show (6000 : Nat) = 6 * 1000 by decide, ofNatM_mul M,
          inv_mul_eqM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
      calc M.mul (ofNatM M 6068) (M.inv (ofNatM M 1000))
          = M.mul (M.mul (ofNatM M 6) (M.inv (ofNatM M 6)))
                  (M.mul (ofNatM M 6068) (M.inv (ofNatM M 1000))) := by
              rw [M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide))), one_mulM M]
        _ = M.mul (ofNatM M 6)
                  (M.mul (ofNatM M 6068) (M.mul (M.inv (ofNatM M 6)) (M.inv (ofNatM M 1000)))) := by
              rw [M.mul_assoc, ← M.mul_assoc (M.inv (ofNatM M 6)),
                  M.mul_comm (M.inv (ofNatM M 6)) (ofNatM M 6068), M.mul_assoc (ofNatM M 6068)]
    rw [hfrac, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))] at h1
    have hrem := ln_div_ge_cross M 6068 6000 1 11269 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum := add_ofFracM_same M 1791758 11269 1000000
    have hle_sum : M.le (ofFracM M 1803027 1000000) (M.add (M.ln (ofNatM M 6)) (M.ln (ofFracM M 6068 6000))) := by
      rw [← hsum]; exact add_le_addM M (ln6_lo M) hrem
    exact M.le_trans _ _ _ hle_sum h1
  exact w_lb_of_bounds M (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_lo hL_hi (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) (by decide)

/-- Theorem 2 (analytic): . -/
theorem seven_w_62208_gt_1522 {α : Type} (M : LogExpModel α) :
    M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M 7) (wM M (ofNatM M 62208))) := by
  have ⟨h2lo, h2hi⟩ := ln2_bounds M
  have ⟨h3lo, h3hi⟩ := ln3_bounds M
  have h62208_eq : M.ln (ofNatM M 62208) =
      M.add (M.mul (ofNatM M 8) (M.ln (ofNatM M 2))) (M.mul (ofNatM M 5) (M.ln (ofNatM M 3))) := by
    simpa using ln_two_pow_three_pow M 8 5
  have hL_lo : M.le (ofFracM M 11038 1000) (M.ln (ofNatM M 62208)) := by
    rw [h62208_eq]
    have h8 := M.mul_le_mul_of_nonneg_left (ofNatM M 8) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2lo
    have h5 := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h3lo
    have hadd := add_le_addM M h8 h5
    rw [mul_nat_ofFracM M, mul_nat_ofFracM M, add_ofFracM_same M] at hadd
    exact M.le_trans _ _ _ (ofFracM_le_of_cross M (c := 8 * 693147 + 5 * 1098611) (b := 1000) (d := 1000000) (by decide) (by decide) (by decide)) hadd
  have hL_hi : M.le (M.ln (ofNatM M 62208)) (ofFracM M 11039 1000) := by
    rw [h62208_eq]
    have h8 := M.mul_le_mul_of_nonneg_left (ofNatM M 8) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2hi
    have h5 := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h3hi
    have hadd := add_le_addM M h8 h5
    rw [mul_nat_ofFracM M, mul_nat_ofFracM M, add_ofFracM_same M] at hadd
    exact M.le_trans _ _ _ hadd (ofFracM_le_of_cross M (by decide) (by decide) (by decide))
  have hll_lo : M.le (ofFracM M 2401342 1000000) (M.ln (M.ln (ofNatM M 62208))) := by
    have h1 := ln_le_lnM M (ofFracM_pos M (by decide) (by decide))
      (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) hL_lo
    have h12_eq : M.ln (ofNatM M 12) = M.add (M.ln (ofNatM M 2)) (M.ln (ofNatM M 6)) := by
      rw [show (12 : Nat) = 2 * 6 by decide, ofNatM_mul M,
          ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
    have h12_lo : M.le (ofFracM M 2484905 1000000) (M.ln (ofNatM M 12)) := by
      rw [h12_eq, ← add_ofFracM_same M 693147 1791758 1000000]
      exact add_le_addM M h2lo (ln6_lo M)
    have hdiv_eq : M.ln (ofFracM M 11038 1000) =
        M.add (M.ln (ofNatM M 12)) (M.neg (M.ln (ofFracM M 12000 11038))) := by
      have heq_f : ofFracM M 11038 1000 = M.mul (ofNatM M 12) (M.inv (ofFracM M 12000 11038)) := by
        rw [inv_ofFracM_eq M (by decide) (by decide)]
        dsimp only [ofFracM]
        rw [show (12000 : Nat) = 12 * 1000 by decide, ofNatM_mul M,
            inv_mul_eqM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
        calc M.mul (ofNatM M 11038) (M.inv (ofNatM M 1000))
            = M.mul (M.mul (ofNatM M 12) (M.inv (ofNatM M 12)))
                    (M.mul (ofNatM M 11038) (M.inv (ofNatM M 1000))) := by
                rw [M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide))), one_mulM M]
          _ = M.mul (ofNatM M 12)
                    (M.mul (ofNatM M 11038) (M.mul (M.inv (ofNatM M 12)) (M.inv (ofNatM M 1000)))) := by
                rw [M.mul_assoc, ← M.mul_assoc (M.inv (ofNatM M 12)),
                    M.mul_comm (M.inv (ofNatM M 12)) (ofNatM M 11038), M.mul_assoc (ofNatM M 11038)]
      rw [heq_f, ln_div_eq_subM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
    rw [hdiv_eq] at h1
    have hrem_hi := ln_div_le_cross M 12000 11038 2 83563 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hneg_le : M.le (M.neg (ofFracM M 83563 1000000)) (M.neg (M.ln (ofFracM M 12000 11038))) := by
      have h := M.add_le_add_left (M.neg (ofFracM M 83563 1000000)) _ _ hrem_hi
      rw [neg_addM M] at h
      have h2 := M.add_le_add_left (M.neg (M.ln (ofFracM M 12000 11038))) _ _ h
      rw [M.add_zero, M.add_comm (M.neg (ofFracM M 83563 1000000)),
          ← M.add_assoc, neg_addM M, zero_addM M] at h2
      exact h2
    have hsub : M.add (ofFracM M 2484905 1000000) (M.neg (ofFracM M 83563 1000000)) =
        ofFracM M 2401342 1000000 := by
      rw [← add_ofFracM_same M 2401342 83563 1000000, M.add_assoc, M.add_neg, M.add_zero]
    have hle_sum : M.le (ofFracM M 2401342 1000000)
        (M.add (M.ln (ofNatM M 12)) (M.neg (M.ln (ofFracM M 12000 11038)))) := by
      rw [← hsub]; exact add_le_addM M h12_lo hneg_le
    exact M.le_trans _ _ _ hle_sum h1
  exact w_lb_of_bounds M (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_lo hL_hi (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) (by decide)

/--  (left endpoint for ). -/
theorem five_w_6_gt_1485 {α : Type} (M : LogExpModel α) :
    M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M 5) (wM M (ofNatM M 6))) := by
  have ⟨_, h2hi⟩ := ln2_bounds M
  have ⟨_, h3hi⟩ := ln3_bounds M
  have h6_eq : M.ln (ofNatM M 6) = M.add (M.ln (ofNatM M 2)) (M.ln (ofNatM M 3)) := by
    rw [show (6 : Nat) = 2 * 3 by decide, ofNatM_mul M,
        ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
  have hL_hi : M.le (M.ln (ofNatM M 6)) (ofFracM M 18 10) := by
    rw [h6_eq]
    have hadd := add_le_addM M h2hi h3hi
    rw [add_ofFracM_same M] at hadd
    exact M.le_trans _ _ _ hadd (ofFracM_le_of_cross M (by decide) (by decide) (by decide))
  have hL_lo := ln6_lo M
  have hll_lo : M.le (ofFracM M 583194 1000000) (M.ln (M.ln (ofNatM M 6))) := by
    have h1 := ln_le_lnM M (ofFracM_pos M (by decide) (by decide))
      (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) hL_lo
    exact M.le_trans _ _ _
      (ln_div_ge_cross M 1791758 1000000 3 583194 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)) h1
  exact w_lb_of_bounds M (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_lo hL_hi (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) (by decide)

/--  (left endpoint for ). -/
theorem seven_w_4_gt_1522 {α : Type} (M : LogExpModel α) :
    M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M 7) (wM M (ofNatM M 4))) := by
  have ⟨h2lo, h2hi⟩ := ln2_bounds M
  have h4_eq : M.ln (ofNatM M 4) = M.add (M.ln (ofNatM M 2)) (M.ln (ofNatM M 2)) := by
    rw [show (4 : Nat) = 2 * 2 by decide, ofNatM_mul M,
        ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
  have hL_lo : M.le (ofFracM M 1386294 1000000) (M.ln (ofNatM M 4)) := by
    rw [h4_eq, ← add_ofFracM_same M 693147 693147 1000000]
    exact add_le_addM M h2lo h2lo
  have hL_hi : M.le (M.ln (ofNatM M 4)) (ofFracM M 1386298 1000000) := by
    rw [h4_eq, ← add_ofFracM_same M 693149 693149 1000000]
    exact add_le_addM M h2hi h2hi
  have hll_lo : M.le (ofFracM M 326633 1000000) (M.ln (M.ln (ofNatM M 4))) := by
    have h1 := ln_le_lnM M (ofFracM_pos M (by decide) (by decide))
      (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) hL_lo
    exact M.le_trans _ _ _
      (ln_div_ge_cross M 1386294 1000000 3 326633 1000000 (by decide) (by decide) (by decide) (by decide) (by decide)) h1
  exact w_lb_of_bounds M (by decide) (by decide) (by decide) (by decide) (by decide)
    hll_lo hL_hi (M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hL_lo) (by decide)

/-! ### Arithmetic core: `omega (P_r * u) >= r + 1` whenever `u` is not `p_r`-smooth -/

def IsPrimeB (n : Nat) : Bool :=
  if n < 2 then false
  else (List.range n).all fun d =>
    if d < 2 then true else decide (n % d ≠ 0)

def IsPrimeP (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrimeB_iff (n : Nat) : IsPrimeB n = true ↔ IsPrimeP n := by
  dsimp only [IsPrimeB, IsPrimeP]
  constructor
  · intro h
    by_cases hlt : n < 2
    · rw [ite_eq_left hlt] at h; cases h
    · rw [ite_eq_right hlt] at h
      refine ⟨by omega, fun d hd => ?_⟩
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hp
        · obtain ⟨c, hc⟩ := hd; simp at hc; omega
        · exact hp
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hn : d = n
        · exact Or.inr hn
        · exfalso
          have hcheck := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
          rw [ite_eq_right (by omega : ¬ d < 2)] at hcheck
          exact of_decide_eq_true hcheck (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn2, hdiv⟩
    rw [ite_eq_right (by omega : ¬ n < 2)]
    apply List.all_eq_true.mpr
    intro d hd
    have hlt : d < n := List.mem_range.mp hd
    by_cases h2 : d < 2
    · exact ite_eq_left h2
    · rw [ite_eq_right h2]
      apply decide_eq_true
      intro hmod
      rcases hdiv d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

def omega (m : Nat) : Nat :=
  (List.range (m + 1)).countP (fun d => IsPrimeB d && decide (d ∣ m))

def listProd : List Nat → Nat
  | [] => 1
  | q :: l => q * listProd l

def IsSmooth (pmax u : Nat) : Prop :=
  ∀ q : Nat, IsPrimeP q → q ∣ u → q ≤ pmax

def P4 : Nat := 210
def P6 : Nat := 30030
def primes4 : List Nat := [2, 3, 5, 7]
def primes6 : List Nat := [2, 3, 5, 7, 11, 13]

private theorem countP_eraseP_of_eq {xs : List Nat} (p : Nat → Bool) (a : Nat)
    (ha : a ∈ xs) (hpa : p a = true) :
    (xs.eraseP (fun x => decide (x = a))).countP p + 1 = xs.countP p := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        simp only [List.eraseP_cons, decide_true, ite_true, List.countP_cons, hpa]
      · simp only [List.eraseP_cons, show decide (x = a) = false by simp [hxa],
          Bool.false_eq_true, ite_false, List.countP_cons]
        have ha' : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact False.elim (hxa rfl)
          · exact h
        have hih := ih ha'
        cases p x <;> simp <;> omega

private theorem countP_ge_of_nodup_subset {xs l : List Nat} {p : Nat → Bool}
    (hmem : ∀ a ∈ l, a ∈ xs) (hsat : ∀ a ∈ l, p a = true) (hnd : l.Nodup) :
    l.length ≤ xs.countP p := by
  induction l generalizing xs with
  | nil => simp
  | cons a l ih =>
      have ha_xs : a ∈ xs := hmem a (by simp)
      have hpa : p a = true := hsat a (by simp)
      have ⟨hnot, hlnd⟩ := List.nodup_cons.mp hnd
      have hmem' : ∀ b ∈ l, b ∈ xs.eraseP (fun x => decide (x = a)) := fun b hb => by
        have hne : b ≠ a := fun h => hnot (h ▸ hb)
        exact (List.mem_eraseP_of_neg (p := fun x => decide (x = a)) (by simp [hne])).2 (hmem b (by simp [hb]))
      have ih' := ih (xs := xs.eraseP (fun x => decide (x = a))) hmem' (fun b hb => hsat b (by simp [hb])) hlnd
      have h_eq := countP_eraseP_of_eq p a ha_xs hpa
      simp only [List.length_cons]
      omega

private theorem mem_dvd_listProd {l : List Nat} {p : Nat} (hp : p ∈ l) : p ∣ listProd l := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
      rcases List.mem_cons.mp hp with rfl | hpl
      · exact Nat.dvd_mul_right p (listProd l)
      · exact Nat.dvd_mul_left_of_dvd (ih hpl) q

private theorem omega_ge_of_primes_and_extra {ps : List Nat} {pmax m : Nat}
    (hps_prime : ∀ p ∈ ps, IsPrimeB p = true)
    (hps_le : ∀ p ∈ ps, p ≤ pmax)
    (hps_nd : ps.Nodup)
    (hm : 0 < m)
    (hdvd_ps : listProd ps ∣ m)
    (hnot_sm : ¬ IsSmooth pmax m) :
    ps.length + 1 ≤ omega m := by
  have hex : ∃ q : Nat, IsPrimeP q ∧ q ∣ m ∧ pmax < q := by
    by_cases h0 : ∃ q : Nat, IsPrimeP q ∧ q ∣ m ∧ pmax < q
    · exact h0
    · exfalso; apply hnot_sm; intro q hqp hqd
      by_cases hle : q ≤ pmax
      · exact hle
      · exact False.elim (h0 ⟨q, hqp, hqd, by omega⟩)
  obtain ⟨q, hqp, hqd, hqgt⟩ := hex
  have hq_not_ps : q ∉ ps := fun hmem => by
    have := hps_le q hmem; omega
  have hnd_all : (q :: ps).Nodup := List.nodup_cons.mpr ⟨hq_not_ps, hps_nd⟩
  have hmem : ∀ p ∈ q :: ps, p ∈ List.range (m + 1) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm hqd))
    · exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.dvd_trans (mem_dvd_listProd h) hdvd_ps)))
  have hsat : ∀ p ∈ q :: ps, (IsPrimeB p && decide (p ∣ m)) = true := by
    intro p hp
    rw [Bool.and_eq_true]
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨(isPrimeB_iff _).mpr hqp, decide_eq_true hqd⟩
    · exact ⟨hps_prime p h, decide_eq_true (Nat.dvd_trans (mem_dvd_listProd h) hdvd_ps)⟩
  have hge := countP_ge_of_nodup_subset hmem hsat hnd_all
  simpa [omega, List.length_cons] using hge

/-- Main Theorem 1: Under `no_7smooth_pair U` (Stormer 1897 / Lehmer 1964: `U = 4375`),
for ALL `n >= 210 * U`, there exists `k` with `6 <= k <= 425` such that
`omega (n + k) * w(k) > 1485 / 1000 = 1.485`. -/
theorem P4_liminf_bound_of_no_7smooth_pair {α : Type} (M : LogExpModel α)
    (U : Nat) (hno7 : ∀ u : Nat, U ≤ u → ¬ (IsSmooth 7 u ∧ IsSmooth 7 (u + 1)))
    (n : Nat) (hn : P4 * U ≤ n) :
    ∃ k : Nat, 6 ≤ k ∧ k ≤ 425 ∧
      M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) := by
  let r := n % P4
  have hrlt : r < P4 := Nat.mod_lt n (by decide)
  let k0 := if 6 ≤ P4 - r then P4 - r else P4 - r + P4
  have hk0_bounds : 6 ≤ k0 ∧ k0 ≤ 215 := by
    dsimp only [k0]
    by_cases h : 6 ≤ P4 - r
    · rw [ite_eq_left h]; dsimp only [P4] at *; omega
    · rw [ite_eq_right h]; dsimp only [P4] at *; omega
  have hk0_dvd : P4 ∣ (n + k0) := by
    have hdiv : P4 ∣ (n - r) := Nat.dvd_sub_mod n
    have hrle : r ≤ n := Nat.mod_le n P4
    dsimp only [k0]
    by_cases h : 6 ≤ P4 - r
    · rw [ite_eq_left h, show n + (P4 - r) = (n - r) + P4 by omega]
      exact Nat.dvd_add hdiv (Nat.dvd_refl _)
    · rw [ite_eq_right h, show n + (P4 - r + P4) = (n - r) + P4 * 2 by omega]
      exact Nat.dvd_add hdiv (Nat.dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hk0_dvd
  have hu_ge : U ≤ u := by
    have hmul : P4 * U ≤ P4 * u := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < P4)
  have hnot_both := hno7 u hu_ge
  have hpick : ∃ j : Nat, j ≤ 1 ∧ ¬ IsSmooth 7 (u + j) := by
    by_cases h0 : IsSmooth 7 u
    · refine ⟨1, by decide, fun h1 => hnot_both ⟨h0, h1⟩⟩
    · exact ⟨0, by decide, h0⟩
  obtain ⟨j, hj1, hns⟩ := hpick
  let k := k0 + P4 * j
  have hk_bounds : 6 ≤ k ∧ k ≤ 425 := by dsimp only [k, P4] at *; omega
  have hnk_eq : n + k = P4 * (u + j) := by
    dsimp only [k]
    rw [Nat.mul_add, ← hu]; omega
  have homega : 5 ≤ omega (n + k) := by
    have hns_nk : ¬ IsSmooth 7 (n + k) := by
      intro hsm
      apply hns
      intro q hqp hqd
      exact hsm q hqp (by rw [hnk_eq]; exact Nat.dvd_trans hqd (Nat.dvd_mul_left _ _))
    have h := omega_ge_of_primes_and_extra (ps := primes4) (pmax := 7) (m := n + k)
      (by decide) (by decide) (by decide) (by omega)
      (by rw [hnk_eq, show listProd primes4 = P4 by decide]; exact Nat.dvd_mul_right _ _)
      hns_nk
    simpa [primes4] using h
  have hlo6 := five_w_6_gt_1485 M
  have hlo432 := five_w_432_gt_1485 M
  have hw_ge : M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M 5) (wM M (ofNatM M k))) := by
    rcases wM_ge_min_endpoints M (a := ofNatM M 6) (x := ofNatM M k) (b := ofNatM M 432)
        (by simpa [ofNatM, ofNatAux, zero_addM M] using ofNatM_lt_ofNatM M (a := 1) (b := 6) (by decide))
        (ofNatM_le_ofNatM M hk_bounds.1)
        (ofNatM_le_ofNatM M (by omega)) with hl | hr
    · exact M.lt_of_lt_of_le _ _ _ hlo6
        (M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hl)
    · exact M.lt_of_lt_of_le _ _ _ hlo432
        (M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hr)
  have hw_pos : M.lt M.zero (wM M (ofNatM M k)) := by
    have hlt := M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hw_ge
    rcases M.le_total M.zero (wM M (ofNatM M k)) with hle | hge
    · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
      · exact hpos
      · rw [← heq, mul_zeroM M] at hlt; exact False.elim (M.lt_irrefl _ hlt)
    · have hm := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hge
      rw [mul_zeroM M] at hm
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ hlt hm))
  have h5_le : M.le (ofNatM M 5) (ofNatM M (omega (n + k))) := ofNatM_le_ofNatM M homega
  exact ⟨k, hk_bounds.1, hk_bounds.2,
    M.lt_of_lt_of_le _ _ _ hw_ge (mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hw_pos) h5_le)⟩

/-- Main Theorem 2: Under `no_13smooth_pair U` (Stormer 1897 / Lehmer 1964),
for ALL `n >= 30030 * U`, there exists `k` with `4 <= k <= 60063` such that
`omega (n + k) * w(k) > 1522 / 1000 = 1.522`. -/
theorem P6_liminf_bound_of_no_13smooth_pair {α : Type} (M : LogExpModel α)
    (U : Nat) (hno13 : ∀ u : Nat, U ≤ u → ¬ (IsSmooth 13 u ∧ IsSmooth 13 (u + 1)))
    (n : Nat) (hn : P6 * U ≤ n) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ 60063 ∧
      M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) := by
  let r := n % P6
  have hrlt : r < P6 := Nat.mod_lt n (by decide)
  let k0 := if 4 ≤ P6 - r then P6 - r else P6 - r + P6
  have hk0_bounds : 4 ≤ k0 ∧ k0 ≤ 30033 := by
    dsimp only [k0]
    by_cases h : 4 ≤ P6 - r
    · rw [ite_eq_left h]; dsimp only [P6] at *; omega
    · rw [ite_eq_right h]; dsimp only [P6] at *; omega
  have hk0_dvd : P6 ∣ (n + k0) := by
    have hdiv : P6 ∣ (n - r) := Nat.dvd_sub_mod n
    have hrle : r ≤ n := Nat.mod_le n P6
    dsimp only [k0]
    by_cases h : 4 ≤ P6 - r
    · rw [ite_eq_left h, show n + (P6 - r) = (n - r) + P6 by omega]
      exact Nat.dvd_add hdiv (Nat.dvd_refl _)
    · rw [ite_eq_right h, show n + (P6 - r + P6) = (n - r) + P6 * 2 by omega]
      exact Nat.dvd_add hdiv (Nat.dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hk0_dvd
  have hu_ge : U ≤ u := by
    have hmul : P6 * U ≤ P6 * u := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < P6)
  have hnot_both := hno13 u hu_ge
  have hpick : ∃ j : Nat, j ≤ 1 ∧ ¬ IsSmooth 13 (u + j) := by
    by_cases h0 : IsSmooth 13 u
    · refine ⟨1, by decide, fun h1 => hnot_both ⟨h0, h1⟩⟩
    · exact ⟨0, by decide, h0⟩
  obtain ⟨j, hj1, hns⟩ := hpick
  let k := k0 + P6 * j
  have hk_bounds : 4 ≤ k ∧ k ≤ 60063 := by dsimp only [k, P6] at *; omega
  have hnk_eq : n + k = P6 * (u + j) := by
    dsimp only [k]
    rw [Nat.mul_add, ← hu]; omega
  have homega : 7 ≤ omega (n + k) := by
    have hns_nk : ¬ IsSmooth 13 (n + k) := by
      intro hsm
      apply hns
      intro q hqp hqd
      exact hsm q hqp (by rw [hnk_eq]; exact Nat.dvd_trans hqd (Nat.dvd_mul_left _ _))
    have h := omega_ge_of_primes_and_extra (ps := primes6) (pmax := 13) (m := n + k)
      (by decide) (by decide) (by decide) (by omega)
      (by rw [hnk_eq, show listProd primes6 = P6 by decide]; exact Nat.dvd_mul_right _ _)
      hns_nk
    simpa [primes6] using h
  have hlo4 := seven_w_4_gt_1522 M
  have hlo62208 := seven_w_62208_gt_1522 M
  have hw_ge : M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M 7) (wM M (ofNatM M k))) := by
    rcases wM_ge_min_endpoints M (a := ofNatM M 4) (x := ofNatM M k) (b := ofNatM M 62208)
        (by simpa [ofNatM, ofNatAux, zero_addM M] using ofNatM_lt_ofNatM M (a := 1) (b := 4) (by decide))
        (ofNatM_le_ofNatM M hk_bounds.1)
        (ofNatM_le_ofNatM M (by omega)) with hl | hr
    · exact M.lt_of_lt_of_le _ _ _ hlo4
        (M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hl)
    · exact M.lt_of_lt_of_le _ _ _ hlo62208
        (M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hr)
  have hw_pos : M.lt M.zero (wM M (ofNatM M k)) := by
    have hlt := M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) hw_ge
    rcases M.le_total M.zero (wM M (ofNatM M k)) with hle | hge
    · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
      · exact hpos
      · rw [← heq, mul_zeroM M] at hlt; exact False.elim (M.lt_irrefl _ hlt)
    · have hm := M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hge
      rw [mul_zeroM M] at hm
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ hlt hm))
  have h7_le : M.le (ofNatM M 7) (ofNatM M (omega (n + k))) := ofNatM_le_ofNatM M homega
  exact ⟨k, hk_bounds.1, hk_bounds.2,
    M.lt_of_lt_of_le _ _ _ hw_ge (mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hw_pos) h7_le)⟩

#print axioms five_w_432_gt_1485
#print axioms seven_w_62208_gt_1522
#print axioms five_w_6_gt_1485
#print axioms seven_w_4_gt_1522
#print axioms P4_liminf_bound_of_no_7smooth_pair
#print axioms P6_liminf_bound_of_no_13smooth_pair

end Erdos1203Liminf
