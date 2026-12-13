import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A joint residual from the published two-dimensional Beacon recurrence

The selector chooses exactly the two published matrices. Inputs are 0, 1, or 2.
The resulting triangle is an outer enclosure; it is not asserted to be the exact
reachable set, nor an empirically calibrated model of money or demand.
-/

namespace GrayZone.Beacon

noncomputable section

abbrev State := ℝ × ℝ

structure Input where
  selector : Bool
  amount : Fin 3

def coefficient (b : Bool) : ℝ := if b then 1201 else 1200
def stateBound : ℝ := 9600 / 4199
def residualBound : ℝ := 1202 / 4199

def residual₁ (b : Bool) (z : State) : ℝ :=
  (coefficient b * z.1 - z.2) / 9600

def residual₂ (b : Bool) (z : State) : ℝ :=
  (z.1 - coefficient b * z.2) / 9600

def advance (z : State) (u : Input) : State :=
  ((u.amount.val : ℝ) + residual₁ u.selector z, -residual₂ u.selector z)

def Invariant (z : State) : Prop :=
  0 ≤ z.1 ∧ z.2 ≤ 0 ∧ z.1 - z.2 ≤ stateBound

def JointResidual (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ residualBound

theorem bounds_positive : 0 < residualBound ∧ 0 < stateBound := by
  norm_num [residualBound, stateBound]

theorem bound_fixed_point : 2 + residualBound = stateBound := by
  norm_num [residualBound, stateBound]

theorem residual_sum (b : Bool) (z : State) :
    residual₁ b z + residual₂ b z =
      (coefficient b + 1) * (z.1 - z.2) / 9600 := by
  unfold residual₁ residual₂
  ring

theorem joint_residual_of_invariant (b : Bool) (z : State) (hz : Invariant z) :
    JointResidual (residual₁ b z) (residual₂ b z) := by
  rcases hz with ⟨hx, hy, hsum⟩
  unfold stateBound at hsum
  unfold JointResidual residual₁ residual₂ residualBound
  cases b <;> norm_num [coefficient] <;>
    constructor
  all_goals first | linarith | constructor <;> linarith

theorem zero_invariant : Invariant (0, 0) := by
  norm_num [Invariant, stateBound]

theorem advance_invariant (z : State) (u : Input) (hz : Invariant z) :
    Invariant (advance z u) := by
  obtain ⟨hr₁, hr₂, hsum⟩ := joint_residual_of_invariant u.selector z hz
  have hk₀ : (0 : ℝ) ≤ u.amount.val := Nat.cast_nonneg _
  have hk₂ : (u.amount.val : ℝ) ≤ 2 := by
    have h : u.amount.val ≤ 2 := Nat.le_of_lt_succ u.amount.isLt
    exact_mod_cast h
  dsimp [Invariant, advance]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← bound_fixed_point]
  linarith

def trajectory (inputs : ℕ → Input) : ℕ → State
  | 0 => (0, 0)
  | n + 1 => advance (trajectory inputs n) (inputs n)

/-- Arbitrary finite histories, not an unrolling to a fixed test horizon. -/
theorem trajectory_invariant (inputs : ℕ → Input) (n : ℕ) :
    Invariant (trajectory inputs n) := by
  induction n with
  | zero => exact zero_invariant
  | succ n ih => exact advance_invariant _ _ ih

theorem trajectory_joint_residual (inputs : ℕ → Input) (n : ℕ) (b : Bool) :
    JointResidual (residual₁ b (trajectory inputs n))
      (residual₂ b (trajectory inputs n)) :=
  joint_residual_of_invariant b _ (trajectory_invariant inputs n)

theorem component_bounds {x y : ℝ} (h : JointResidual x y) :
    x ≤ residualBound ∧ y ≤ residualBound := by
  rcases h with ⟨hx, hy, hxy⟩
  exact ⟨by linarith, by linarith⟩

/-- An independently justified nonnegative scaling transfers the enclosure. -/
theorem scaled_joint_residual {x y scale : ℝ} (h : JointResidual x y)
    (hs : 0 ≤ scale) :
    0 ≤ scale * x ∧ 0 ≤ scale * y ∧
      scale * x + scale * y ≤ scale * residualBound := by
  rcases h with ⟨hx, hy, hxy⟩
  refine ⟨mul_nonneg hs hx, mul_nonneg hs hy, ?_⟩
  nlinarith

theorem net_depletion_enclosure {x y d : ℝ} (h : JointResidual x y) :
    d ≤ d + x + y ∧ d + x + y ≤ d + residualBound := by
  rcases h with ⟨hx, hy, hxy⟩
  exact ⟨by linarith, by linarith⟩

/-- Two component bounds alone do not establish the joint bound. -/
theorem rectangle_does_not_imply_joint :
    (0 ≤ residualBound ∧ residualBound ≤ residualBound) ∧
    ¬ JointResidual residualBound residualBound := by
  norm_num [JointResidual, residualBound]

/-- The example has an actual nonzero residual, not just a vacuous zero state. -/
theorem nonzero_reachable_residual :
    let u : Input := ⟨false, ⟨2, by decide⟩⟩
    residual₁ false (advance (0, 0) u) = 1 / 4 ∧
    residual₂ false (advance (0, 0) u) = 1 / 4800 := by
  norm_num [advance, residual₁, residual₂, coefficient]

end

end GrayZone.Beacon
