import Erdos1203
import Erdos1203Analytic
import Erdos1203Liminf

/- Independent signatures. Each proof must have the stated type without
   discharging extra hypotheses. The two LogExpModel structures are separate
   parameters. Neither is instantiated here. -/
namespace Erdos1203Contract

section Arithmetic
open Erdos1203

example : primes16 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := rfl
example : P16 = 32589158477190044730 := rfl
example (p : Nat) : IsPrime p =
    (2 ≤ p && (List.range (p + 1)).all (fun d => decide (d ∣ p → d = 1 ∨ d = p))) := rfl
example (n : Nat) : omega n =
    (List.range (n + 1)).countP (fun p => IsPrime p && decide (p ∣ n)) := rfl

example : ∀ n : Nat, ∃ k : Nat, 3 ≤ k ∧ k ≤ P16 + 2 ∧ P16 ∣ (n + k) :=
  uniform_lower_bound_core
example : ∀ {m : Nat}, 0 < m → P16 ∣ m → 16 ≤ omega m :=
  @P16_dvd_omega_ge_16
theorem arithmetic16 : ∀ n : Nat, ∃ k : Nat, 3 ≤ k ∧ k ≤ P16 + 2 ∧ 16 ≤ omega (n + k) :=
  uniform_lower_bound_omega

end Arithmetic

section Uniform
open Erdos1203Analytic

example : P16 = Erdos1203.P16 := rfl
example : primes9 = Erdos1203.primes16.take 9 := rfl
example : IsPrime = Erdos1203.IsPrime := rfl
example : omega = Erdos1203.omega := rfl

variable {α : Type} (M : LogExpModel α)
example : ofNatM M 0 = M.zero := rfl
example (n : Nat) : ofNatM M (n + 1) = M.add (ofNatM M n) M.one := rfl
example (p q : Nat) : ofFracM M p q = M.mul (ofNatM M p) (M.inv (ofNatM M q)) := rfl
example (x : α) : wM M x = M.mul (M.ln (M.ln x)) (M.inv (M.ln x)) := rfl

example : M.lt (wM M (ofNatM M N16)) (wM M (ofNatM M 3)) := w_P16_add_2_lt_w3 M
theorem analytic16 : ∀ {k : Nat}, 3 ≤ k → k ≤ N16 →
    M.lt (ofFracM M 135502 100000) (M.mul (ofNatM M 16) (wM M (ofNatM M k))) :=
  @P16_uniform_analytic α M

example : ∀ n : Nat, ∃ k : Nat, 4 ≤ k ∧ k ≤ N9 ∧ 9 ≤ omega (n + k) :=
  P9_uniform_omega
example : M.lt (wM M (ofNatM M N9)) (wM M (ofNatM M 4)) := w_P9_add_3_lt_w4 M
example : ∀ {k : Nat}, 4 ≤ k → k ≤ N9 →
    M.lt (ofFracM M 138401 100000) (M.mul (ofNatM M 9) (wM M (ofNatM M k))) :=
  @P9_uniform_analytic α M

-- The final statement only requires 3 ≤ k. Both lemmas above use 4 ≤ k.
theorem uniform9 : ∀ n : Nat, ∃ k : Nat, 3 ≤ k ∧ k ≤ N9 ∧
    M.lt (ofFracM M 138401 100000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) :=
  P9_uniform_lower_bound_full M

end Uniform

section Conditional
open Erdos1203Liminf

example : P4 = 210 := rfl
example : P6 = 30030 := rfl
example (p : Nat) : IsPrimeP p = (2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) := rfl
example : ∀ p : Nat, IsPrimeB p = true ↔ IsPrimeP p := isPrimeB_iff
example (n : Nat) : omega n =
    (List.range (n + 1)).countP (fun p => IsPrimeB p && decide (p ∣ n)) := rfl
example (b u : Nat) : IsSmooth b u = (∀ p : Nat, IsPrimeP p → p ∣ u → p ≤ b) := rfl

variable {α : Type} (M : LogExpModel α)
example : ofNatM M 0 = M.zero := rfl
example (n : Nat) : ofNatM M (n + 1) = M.add (ofNatM M n) M.one := rfl
example (p q : Nat) : ofFracM M p q = M.mul (ofNatM M p) (M.inv (ofNatM M q)) := rfl
example (x : α) : wM M x = M.mul (M.ln (M.ln x)) (M.inv (M.ln x)) := rfl

theorem conditional4 : ∀ U : Nat,
    (∀ u : Nat, U ≤ u → ¬ (IsSmooth 7 u ∧ IsSmooth 7 (u + 1))) →
    ∀ n : Nat, 210 * U ≤ n → ∃ k : Nat, 6 ≤ k ∧ k ≤ 425 ∧
      M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) :=
  P4_liminf_bound_of_no_7smooth_pair M

theorem conditional6 : ∀ U : Nat,
    (∀ u : Nat, U ≤ u → ¬ (IsSmooth 13 u ∧ IsSmooth 13 (u + 1))) →
    ∀ n : Nat, 30030 * U ≤ n → ∃ k : Nat, 4 ≤ k ∧ k ≤ 60063 ∧
      M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) :=
  P6_liminf_bound_of_no_13smooth_pair M

end Conditional

-- BEGIN numerical checks
section UniformEndpoints
open Erdos1203Analytic
variable {α : Type} (M : LogExpModel α)
example : P16 = 32589158477190044730 := rfl
example : N16 = P16 + 2 := rfl
example : M.lt (ofFracM M 135502 100000) (M.mul (ofNatM M 16) (wM M (ofNatM M N16))) :=
  sixteen_w_P16_add_2_gt_135502 M
example : P9 = 223092870 := rfl
example : N9 = P9 + 3 := rfl
example : M.lt (ofFracM M 138401 100000) (M.mul (ofNatM M 9) (wM M (ofNatM M N9))) :=
  nine_w_P9_add_3_gt_138401 M
end UniformEndpoints
section ConditionalEndpoints
open Erdos1203Liminf
variable {α : Type} (M : LogExpModel α)
example : M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M 5) (wM M (ofNatM M 6))) :=
  five_w_6_gt_1485 M
example : M.lt (ofFracM M 1485 1000) (M.mul (ofNatM M 5) (wM M (ofNatM M 432))) :=
  five_w_432_gt_1485 M
example : M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M 7) (wM M (ofNatM M 4))) :=
  seven_w_4_gt_1522 M
example : M.lt (ofFracM M 1522 1000) (M.mul (ofNatM M 7) (wM M (ofNatM M 62208))) :=
  seven_w_62208_gt_1522 M
end ConditionalEndpoints
-- END numerical checks

end Erdos1203Contract
