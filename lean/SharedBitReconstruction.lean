/-!
# Shared-Bit Reconstruction from Three-Way Partitions (Core Algebraic & Arithmetic Lemmas)

Formal verification of the key algebraic identities, counterexample, and rank-bound
contradiction inequalities in:
"Sharp nonadaptive query bounds for shared-bit reconstruction from three-way partitions" (FGK, 2026).

Zero external dependencies (pure Lean 4 core).
-/

namespace SharedBitReconstruction

/-- Scaled price function `3 * p(r)` for `r ∈ {1, 2, 3}`:
    `p(1) = 0`, `p(2) = 2`, `p(3) = 8/3`  ==>  `3*p(1) = 0`, `3*p(2) = 6`, `3*p(3) = 8`. -/
def p3 (r : Nat) : Int :=
  match r with
  | 1 => 0
  | 2 => 6
  | 3 => 8
  | _ => 0

/-! ### 1. Section 2: Inversion Identity & Counterexample at `d = 3` -/

/-- For `d = 8/3` (scaled by 3, `3 - d = 1/3`, so `t = 3*(cA + cB + cC) - 3*Pw`),
    the exact count `t` of 3-way bits and `xAB` of AB-only bits are recovered linearly. -/
theorem inversion_three_way_scaled
    (xAB xAC xBC t : Int) :
    let cA := xAB + xAC + t
    let cB := xAB + xBC + t
    let cC := xAC + xBC + t
    let pw3 := 6 * (xAB + xAC + xBC) + 8 * t
    3 * (cA + cB + cC) - pw3 = t ∧
    (cA + cB - cC - t) = 2 * xAB := by
  omega

/-- Proposition 2 counterexample at `d = 3`, `m = 3` on 3 sites:
    Three pairs (`{1,2}, {1,3}, {2,3}`) vs. two copies of the triple (`{1,2,3}`).
    For any number `r ∈ {1, 2, 3}` of classes occupied by the 3 sites, both give `0, 4, 6`. -/
def threePairsPrice_d3 (r : Nat) : Int :=
  match r with
  | 1 => 0      -- all 3 pairs in 1 class: 3 * 0 = 0
  | 2 => 4      -- 1 pair inside, 2 pairs cross: 0 + 2 + 2 = 4
  | 3 => 6      -- all 3 pairs cross: 2 + 2 + 2 = 6
  | _ => 0

def twoTriplesPrice_d3 (r : Nat) : Int :=
  match r with
  | 1 => 0      -- 2 * 0 = 0
  | 2 => 4      -- 2 * 2 = 4
  | 3 => 6      -- 2 * 3 = 6
  | _ => 0

theorem counterexample_d3_indistinguishable (r : Nat) :
    threePairsPrice_d3 r = twoTriplesPrice_d3 r := by
  cases r with
  | zero => rfl
  | succ r1 =>
    cases r1 with
    | zero => rfl
    | succ r2 =>
      cases r2 with
      | zero => rfl
      | succ r3 =>
        cases r3 with
        | zero => rfl
        | succ _ => rfl

/-! ### 2. Section 3: Lower-Bound Inclusion-Exclusion Coefficient Identity -/

/-- An edge meeting `r ∈ {1, 2, 3}` classes lies in `3 - r` complements `V \ A_i`,
    and lies in `1` class `A_i` iff `r = 1`.
    Its coefficient in `8*G(V) - 2*∑ G(V \ A_i) - 4*∑ G(A_i)` equals `p3 r`. -/
theorem lower_bound_edge_coeff (r : Nat) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    8 - 2 * (3 - (r : Int)) - 4 * (if r = 1 then 1 else 0) = p3 r := by
  have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

/-- Graph-component lower bound at the endpoint `m = 2^k - 1`:
    Every component of size `r ≥ 3` has at least `r - 1` edges, and `3 * (r - 1) ≥ 2 * r`. -/
theorem component_bound_ge_three (r : Nat) (hr : 3 ≤ r) :
    2 * r ≤ 3 * (r - 1) := by
  omega

/-! ### 3. Section 5: Triangular Matrix Rank-Bound Contradictions -/

/-- Case `s = 2` (`2^(k-1) ≤ m ≤ 2^k - 2`):
    The rank bound `2 * (2^k - 2) ≤ 2*m - 1` is impossible. -/
theorem rank_contradiction_s2 (k m : Nat) (hm : m ≤ 2 ^ k - 2) (hk : 2 ≤ k) :
    2 * m - 1 < 2 * (2 ^ k - 2) := by
  have hpow : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Case `s = 3` (`m = 2^k - 1`, `k ≥ 2`):
    The rank bound `3 * (2^k - 2) ≤ 2*m - 1` is impossible. -/
theorem rank_contradiction_s3 (k m : Nat) (hm : m = 2 ^ k - 1) (hk : 2 ≤ k) :
    2 * m - 1 < 3 * (2 ^ k - 2) := by
  have hpow : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-! ### 4. Section 6: Two-Bit Linear Remainder Constraint (`m = 2`, `n > 6`) -/

/-- If a three-way partition detects `b` pairs and `a` singletons (for `n > 6`),
    then `2*b + a ≤ 4` (if `b = 2` then `a = 0`; if `b = 1` then `a ≤ 2`; if `b = 0` then `a ≤ 2`). -/
theorem two_bit_query_weight_bound (a b : Nat)
    (h_case : (b = 2 ∧ a = 0) ∨ (b = 1 ∧ a ≤ 2) ∨ (b = 0 ∧ a ≤ 2)) :
    2 * b + a ≤ 4 := by
  omega

end SharedBitReconstruction
