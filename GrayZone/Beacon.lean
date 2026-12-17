import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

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


/-! ## Sharp support for a parameterized symmetric positive Beacon recurrence

This is an independently specified normalized family.  It concerns a common
nonnegative off-diagonal coefficient, a switching diagonal, a nonnegative
bounded input, and a contraction.  No claim is made for arbitrary matrices or
outside the stated parameter family.  The four extrema are supremal bounds,
not assertions that a finite trajectory attains the limiting fixed point. -/

namespace GrayZone.Beacon.Parametric

open Filter Topology

noncomputable section

structure Parameters where
  A : ℝ
  b : ℝ
  K : ℝ
  b_nonneg : 0 ≤ b
  b_le_A : b ≤ A
  contract : A + b < 1
  K_nonneg : 0 ≤ K

structure Step (p : Parameters) where
  a : ℝ
  k : ℝ
  a_lower : p.b ≤ a
  a_upper : a ≤ p.A
  k_nonneg : 0 ≤ k
  k_upper : k ≤ p.K

/-- Positive coordinates (u,v) correspond to the original (z₀,-z₁). -/
abbrev State := ℝ × ℝ

def sumLimit (p : Parameters) : ℝ := p.K / (1 - (p.A + p.b))
def diffLimit (p : Parameters) : ℝ := p.K / (1 - (p.A - p.b))
def upperU (p : Parameters) : ℝ := (sumLimit p + diffLimit p) / 2
def upperV (p : Parameters) : ℝ := (sumLimit p - diffLimit p) / 2

def first (p : Parameters) (a : ℝ) (z : State) : ℝ := a * z.1 + p.b * z.2
def second (p : Parameters) (a : ℝ) (z : State) : ℝ := p.b * z.1 + a * z.2
def maxFirst (p : Parameters) : ℝ := first p p.A (upperU p, upperV p)
def maxSecond (p : Parameters) : ℝ := second p p.A (upperU p, upperV p)

def advance (p : Parameters) (z : State) (i : Step p) : State :=
  (i.k + first p i.a z, second p i.a z)

def trajectory (p : Parameters) (inputs : ℕ → Step p) : ℕ → State
  | 0 => (0, 0)
  | n + 1 => advance p (trajectory p inputs n) (inputs n)

theorem parameter_guards (p : Parameters) :
    0 ≤ p.A ∧ 0 ≤ p.A + p.b ∧ 0 ≤ p.A - p.b ∧
    p.A - p.b < 1 ∧ 0 < 1 - (p.A + p.b) ∧ 0 < 1 - (p.A - p.b) := by
  have hb := p.b_nonneg
  have hA := p.b_le_A
  have hc := p.contract
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem sum_diff_fixed (p : Parameters) :
    sumLimit p = p.K + (p.A + p.b) * sumLimit p ∧
    diffLimit p = p.K + (p.A - p.b) * diffLimit p := by
  have h := parameter_guards p
  have hs : sumLimit p * (1 - (p.A + p.b)) = p.K := by
    unfold sumLimit
    exact div_mul_cancel₀ _ (ne_of_gt h.2.2.2.2.1)
  have ht : diffLimit p * (1 - (p.A - p.b)) = p.K := by
    unfold diffLimit
    exact div_mul_cancel₀ _ (ne_of_gt h.2.2.2.2.2)
  exact ⟨by nlinarith only [hs], by nlinarith only [ht]⟩

theorem fixed_guards (p : Parameters) :
    0 ≤ upperV p ∧ upperV p ≤ upperU p := by
  have h := parameter_guards p
  have ht : 0 ≤ diffLimit p := div_nonneg p.K_nonneg h.2.2.2.2.2.le
  have hst : diffLimit p ≤ sumLimit p := by
    unfold diffLimit sumLimit
    exact div_le_div_of_nonneg_left p.K_nonneg h.2.2.2.2.1 (by linarith [p.b_nonneg])
  unfold upperU upperV
  exact ⟨by linarith, by linarith⟩

theorem fixed_point (p : Parameters) :
    upperU p = p.K + maxFirst p ∧ upperV p = maxSecond p := by
  obtain ⟨hs, ht⟩ := sum_diff_fixed p
  unfold maxFirst maxSecond first second
  dsimp
  unfold upperU upperV
  constructor <;> nlinarith only [hs, ht]

/-- Strong inductive invariant: both component bounds and the difference bound. -/
def Invariant (p : Parameters) (z : State) : Prop :=
  0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ upperU p ∧ z.2 ≤ upperV p ∧
  z.1 - z.2 ≤ upperU p - upperV p

theorem zero_invariant (p : Parameters) : Invariant p (0, 0) := by
  obtain ⟨hv, huv⟩ := fixed_guards p
  dsimp [Invariant]
  exact ⟨le_rfl, le_rfl, by linarith, hv, by linarith⟩

theorem advance_invariant (p : Parameters) (z : State) (i : Step p)
    (h : Invariant p z) : Invariant p (advance p z i) := by
  obtain ⟨hzv, hzu, hu, hv, hd⟩ := h
  have hzu0 : 0 ≤ z.1 := hzv.trans hzu
  have ha0 : 0 ≤ i.a := p.b_nonneg.trans i.a_lower
  obtain ⟨hV, hUV⟩ := fixed_guards p
  have hU : 0 ≤ upperU p := hV.trans hUV
  have h1 := mul_le_mul i.a_upper hu hzu0 (parameter_guards p).1
  have h2 := mul_le_mul_of_nonneg_left hv p.b_nonneg
  have h3 := mul_le_mul_of_nonneg_left hu p.b_nonneg
  have h4 := mul_le_mul i.a_upper hv hzv (parameter_guards p).1
  have h5 := mul_nonneg p.b_nonneg hzu0
  have h6 := mul_nonneg ha0 hzv
  have h7 := mul_nonneg (sub_nonneg.mpr i.a_lower) (sub_nonneg.mpr hzu)
  have h8 := mul_le_mul (sub_le_sub_right i.a_upper p.b) hd
    (sub_nonneg.mpr hzu) (sub_nonneg.mpr p.b_le_A)
  have hf := fixed_point p
  unfold maxFirst maxSecond first second at hf
  dsimp [Invariant, advance, first, second]
  exact ⟨by linarith, by nlinarith only [i.k_nonneg, h7],
    by linarith [i.k_upper, hf.1], by linarith [hf.2],
    by nlinarith only [h8, i.k_upper, hf.1, hf.2]⟩

theorem trajectory_invariant (p : Parameters) (inputs : ℕ → Step p) (n : ℕ) :
    Invariant p (trajectory p inputs n) := by
  induction n with
  | zero => exact zero_invariant p
  | succ n ih => exact advance_invariant p _ _ ih

/-- A single envelope captures exactly the extrema needed by the declared audit
  specification and the net-depletion specification; not all linear directions. -/
def Support (p : Parameters) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ maxFirst p ∧ 0 ≤ y ∧ y ≤ maxSecond p ∧
  0 ≤ x + y ∧ x + y ≤ maxFirst p + maxSecond p ∧
  0 ≤ x - y ∧ x - y ≤ maxFirst p - maxSecond p

theorem support_of_invariant (p : Parameters) (z : State) (a : ℝ)
    (hal : p.b ≤ a) (hau : a ≤ p.A) (hz : Invariant p z) :
    Support p (first p a z) (second p a z) := by
  obtain ⟨hzv, hzu, hu, hv, hd⟩ := hz
  have hzu0 := hzv.trans hzu
  have ha0 := p.b_nonneg.trans hal
  have hA0 := (parameter_guards p).1
  have h1 := mul_le_mul hau hu hzu0 hA0
  have h2 := mul_le_mul_of_nonneg_left hv p.b_nonneg
  have h3 := mul_le_mul_of_nonneg_left hu p.b_nonneg
  have h4 := mul_le_mul hau hv hzv hA0
  have h5 := mul_nonneg ha0 hzu0
  have h6 := mul_nonneg p.b_nonneg hzv
  have h7 := mul_nonneg p.b_nonneg hzu0
  have h8 := mul_nonneg ha0 hzv
  have h9 := mul_nonneg (sub_nonneg.mpr hal) (sub_nonneg.mpr hzu)
  have h10 := mul_le_mul (sub_le_sub_right hau p.b) hd
    (sub_nonneg.mpr hzu) (sub_nonneg.mpr p.b_le_A)
  unfold Support maxFirst maxSecond first second
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · nlinarith only [h9]
  · nlinarith only [h10]

theorem trajectory_support (p : Parameters) (inputs : ℕ → Step p) (n : ℕ)
    (a : ℝ) (hal : p.b ≤ a) (hau : a ≤ p.A) :
    Support p (first p a (trajectory p inputs n)) (second p a (trajectory p inputs n)) :=
  support_of_invariant p _ a hal hau (trajectory_invariant p inputs n)

def maximal (p : Parameters) : Step p :=
  ⟨p.A, p.K, p.b_le_A, le_rfl, p.K_nonneg, le_rfl⟩

def maximalTrajectory (p : Parameters) : ℕ → State :=
  trajectory p (fun _ => maximal p)

/-- Exact finite-horizon diagonalization, not finite enumeration. -/
theorem maximal_closed_form (p : Parameters) (n : ℕ) :
    (maximalTrajectory p n).1 + (maximalTrajectory p n).2 =
      sumLimit p * (1 - (p.A + p.b)^n) ∧
    (maximalTrajectory p n).1 - (maximalTrajectory p n).2 =
      diffLimit p * (1 - (p.A - p.b)^n) := by
  induction n with
  | zero => simp [maximalTrajectory, trajectory]
  | succ n ih =>
    let z := maximalTrajectory p n
    have hs : z.1 + z.2 = sumLimit p * (1 - (p.A + p.b)^n) := ih.1
    have ht : z.1 - z.2 = diffLimit p * (1 - (p.A - p.b)^n) := ih.2
    have hf := sum_diff_fixed p
    change (advance p z (maximal p)).1 + (advance p z (maximal p)).2 = _ ∧
      (advance p z (maximal p)).1 - (advance p z (maximal p)).2 = _
    constructor
    · calc
        _ = p.K + (p.A + p.b) * (z.1 + z.2) := by simp [advance, maximal, first, second]; ring
        _ = p.K + (p.A + p.b) * (sumLimit p * (1 - (p.A + p.b)^n)) := by rw [hs]
        _ = sumLimit p * (1 - (p.A + p.b)^(n+1)) := by rw [pow_succ]; nlinarith only [hf.1]
    · calc
        _ = p.K + (p.A - p.b) * (z.1 - z.2) := by simp [advance, maximal, first, second]; ring
        _ = p.K + (p.A - p.b) * (diffLimit p * (1 - (p.A - p.b)^n)) := by rw [ht]
        _ = diffLimit p * (1 - (p.A - p.b)^(n+1)) := by rw [pow_succ]; nlinarith only [hf.2]

theorem maximal_limit (p : Parameters) :
    Tendsto (fun n => (maximalTrajectory p n).1) atTop (𝓝 (upperU p)) ∧
    Tendsto (fun n => (maximalTrajectory p n).2) atTop (𝓝 (upperV p)) := by
  have h := parameter_guards p
  have hs : Tendsto (fun n : ℕ => (p.A+p.b)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.2.1 p.contract
  have ht : Tendsto (fun n : ℕ => (p.A-p.b)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.2.2.1 h.2.2.2.1
  have hs' : Tendsto (fun n : ℕ => sumLimit p * (1 - (p.A+p.b)^n))
      atTop (𝓝 (sumLimit p)) := by
    have hc : Tendsto (fun _ : ℕ => sumLimit p) atTop (𝓝 (sumLimit p)) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds
    simpa using hc.mul (h1.sub hs)
  have ht' : Tendsto (fun n : ℕ => diffLimit p * (1 - (p.A-p.b)^n))
      atTop (𝓝 (diffLimit p)) := by
    have hc : Tendsto (fun _ : ℕ => diffLimit p) atTop (𝓝 (diffLimit p)) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds
    simpa using hc.mul (h1.sub ht)
  have hsum := hs'.congr (fun n => (maximal_closed_form p n).1.symm)
  have hdiff := ht'.congr (fun n => (maximal_closed_form p n).2.symm)
  constructor
  · have hlim := (hsum.add hdiff).div_const 2
    apply hlim.congr
    intro n
    ring
  · have hlim := (hsum.sub hdiff).div_const 2
    apply hlim.congr
    intro n
    ring

theorem maximal_residual_limit (p : Parameters) :
    Tendsto (fun n => first p p.A (maximalTrajectory p n)) atTop (𝓝 (maxFirst p)) ∧
    Tendsto (fun n => second p p.A (maximalTrajectory p n)) atTop (𝓝 (maxSecond p)) := by
  obtain ⟨hu,hv⟩ := maximal_limit p
  constructor
  · exact (tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hv)
  · exact (tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hv)

/-- Every upper bound on the projected residuals is at least the displayed
supremum. Together with trajectory_support and the zero history these are exact
support bounds for the four projections, even if the limiting point is not attained. -/
theorem support_is_sharp (p : Parameters) (f : ℝ → ℝ → ℝ)
    (hf : f = (fun x _ => x) ∨ f = (fun _ y => y) ∨
      f = (fun x y => x+y) ∨ f = (fun x y => x-y)) (M : ℝ)
    (upper : ∀ n, f (first p p.A (maximalTrajectory p n))
      (second p p.A (maximalTrajectory p n)) ≤ M) :
    f (maxFirst p) (maxSecond p) ≤ M := by
  obtain ⟨h₁,h₂⟩ := maximal_residual_limit p
  rcases hf with rfl | rfl | rfl | rfl
  · exact le_of_tendsto' h₁ upper
  · exact le_of_tendsto' h₂ upper
  · exact le_of_tendsto' (h₁.add h₂) upper
  · exact le_of_tendsto' (h₁.sub h₂) upper

/-- The published recurrence is a concrete instance of the parameter family. -/
def published : Parameters :=
  ⟨1201 / 9600, 1 / 9600, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

def publishedStep (i : GrayZone.Beacon.Input) : Step published := by
  have hk : i.amount.val ≤ 2 := Nat.le_of_lt_succ i.amount.isLt
  have hk' : (i.amount.val : ℝ) ≤ 2 := by exact_mod_cast hk
  refine ⟨GrayZone.Beacon.coefficient i.selector / 9600, (i.amount.val : ℝ),
    ?_, ?_, Nat.cast_nonneg _, hk'⟩ <;> cases i.selector <;> norm_num [published, GrayZone.Beacon.coefficient]

theorem published_trajectory (inputs : ℕ → GrayZone.Beacon.Input) (n : ℕ) :
    trajectory published (fun t => publishedStep (inputs t)) n =
      ((GrayZone.Beacon.trajectory inputs n).1, -(GrayZone.Beacon.trajectory inputs n).2) := by
  induction n with
  | zero => simp [trajectory, GrayZone.Beacon.trajectory]
  | succ n ih =>
    rw [trajectory, GrayZone.Beacon.trajectory, ih]
    apply Prod.ext <;> simp [advance, GrayZone.Beacon.advance, publishedStep, published,
      first, second, GrayZone.Beacon.residual₁, GrayZone.Beacon.residual₂] <;> ring

theorem published_residual_limits :
    maxFirst published = 8406 / 29393 ∧ maxSecond published = 8 / 29393 := by
  norm_num [maxFirst, maxSecond, first, second, upperU, upperV, sumLimit, diffLimit, published]

theorem published_support (inputs : ℕ → GrayZone.Beacon.Input) (n : ℕ) (b : Bool) :
    Support published
      (GrayZone.Beacon.residual₁ b (GrayZone.Beacon.trajectory inputs n))
      (GrayZone.Beacon.residual₂ b (GrayZone.Beacon.trajectory inputs n)) := by
  have h := trajectory_support published (fun t => publishedStep (inputs t)) n
    (GrayZone.Beacon.coefficient b / 9600)
    (by cases b <;> norm_num [published, GrayZone.Beacon.coefficient])
    (by cases b <;> norm_num [published, GrayZone.Beacon.coefficient])
  rw [published_trajectory] at h
  have hx : first published (GrayZone.Beacon.coefficient b / 9600)
      ((GrayZone.Beacon.trajectory inputs n).1, -(GrayZone.Beacon.trajectory inputs n).2) =
    GrayZone.Beacon.residual₁ b (GrayZone.Beacon.trajectory inputs n) := by
    simp [first, published, GrayZone.Beacon.residual₁]; ring
  have hy : second published (GrayZone.Beacon.coefficient b / 9600)
      ((GrayZone.Beacon.trajectory inputs n).1, -(GrayZone.Beacon.trajectory inputs n).2) =
    GrayZone.Beacon.residual₂ b (GrayZone.Beacon.trajectory inputs n) := by
    simp [second, published, GrayZone.Beacon.residual₂]; ring
  rwa [hx, hy] at h

end
end GrayZone.Beacon.Parametric
