import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Rational relations among multiple zeta values of fixed weight

OEIS A038360 and A216714. Saito, Tanaka and Wakabayashi,
J. Integer Sequences 14 (2011), Table 1, describe the rank as the
dimension of the kernel of evaluation on admissible indices.
A038360 starts at weight 3, corresponding to index 6 of A216714.
Credit: @AuroraDysis
-/

namespace OMA.S_oeis_a038360

/-- Positive exponents of total weight w, with leading exponent at least two. -/
def Index (w : ℕ) :=
  {s : List ℕ // s.sum = w ∧ 2 ≤ s.headD 0 ∧ ∀ k ∈ s, 0 < k}

/-- Sum over strictly decreasing positive summation indices. -/
noncomputable def mzv (s : List ℕ) : ℝ :=
  ∑' m : {f : Fin s.length → ℕ // StrictAnti f},
    ∏ j : Fin s.length, ((m.val j + 1 : ℝ) ^ s.get j)⁻¹

/-- Evaluate a finitely supported rational combination of the formal indices. -/
noncomputable def evaluation (w : ℕ) : (Index w →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (fun i : Index w => mzv i.val)

/-- The Padovan numbers in weight indexing, with d(w) = A000931(w+3). -/
def padovanWeight : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => padovanWeight (n + 1) + padovanWeight n

theorem main : ∀ w : ℕ, 3 ≤ w →
    Module.finrank ℚ (LinearMap.ker (evaluation w)) = 2 ^ (w - 2) - padovanWeight w := by
  sorry

end OMA.S_oeis_a038360
