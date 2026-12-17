import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logistics decisions under bounded uncertainty

All quantities are real. An order is chosen before the current depletion is
known. This file proves exact conditions relative to the declared intervals;
it does not prove that a forecast interval contains actual future demand.
-/

namespace GrayZone.Logistics

noncomputable section

/-- Original, unreduced constraints for one actual depletion. -/
def StepSafe (C Q A Z i q w : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ Q ∧ i + q ≤ C ∧ A ≤ i + q - w ∧ i + q - w ≤ Z

/-- One common order must satisfy the original constraints for every depletion. -/
def RobustStep (C Q A Z i q L H : ℝ) : Prop :=
  ∀ w : ℝ, L ≤ w → w ≤ H → StepSafe C Q A Z i q w

/-- The reduced, complete menu of robust orders. -/
def OrderMenu (C Q A Z i q L H : ℝ) : Prop :=
  max 0 (A + H - i) ≤ q ∧ q ≤ min Q (min (C - i) (Z + L - i))

/-- D3: the reduced menu is both sound and complete. Nonempty uncertainty is explicit. -/
theorem robustStep_iff_menu {C Q A Z i q L H : ℝ} (hLH : L ≤ H) :
    RobustStep C Q A Z i q L H ↔ OrderMenu C Q A Z i q L H := by
  constructor
  · intro h
    rcases h L le_rfl hLH with ⟨hq0, hqQ, hqC, _, hZ⟩
    have hA := (h H hLH le_rfl).2.2.2.1
    constructor
    · exact max_le hq0 (by linarith)
    · exact le_min hqQ (le_min (by linarith) (by linarith))
  · rintro ⟨hlo, hhi⟩ w hwL hwH
    obtain ⟨hq0, hqA⟩ := max_le_iff.mp hlo
    obtain ⟨hqQ, hrest⟩ := le_min_iff.mp hhi
    obtain ⟨hqC, hqZ⟩ := le_min_iff.mp hrest
    exact ⟨hq0, hqQ, by linarith, by linarith, by linarith⟩

/-- The largest symmetric forecast error admitted by this fixed order and target. -/
def ErrorBudget (i q A Z p R : ℝ) : ℝ :=
  min p (min (i + q - A - p - R) (Z + p - i - q))

/-- D4: error precision is derived from the original universal constraints. -/
theorem forecast_tolerance_iff {C Q A Z i q p R e : ℝ}
    (he : 0 ≤ e) (hep : e ≤ p) (hR : 0 ≤ R)
    (hq0 : 0 ≤ q) (hqQ : q ≤ Q) (hqC : i + q ≤ C) :
    RobustStep C Q A Z i q (p - e) (p + e + R) ↔
      e ≤ ErrorBudget i q A Z p R := by
  rw [robustStep_iff_menu (by linarith : p - e ≤ p + e + R)]
  unfold OrderMenu ErrorBudget
  constructor
  · rintro ⟨hlo, hhi⟩
    have ha := (max_le_iff.mp hlo).2
    have hz := (le_min_iff.mp (le_min_iff.mp hhi).2).2
    exact le_min hep (le_min (by linarith) (by linarith))
  · intro heB
    obtain ⟨_, heB'⟩ := le_min_iff.mp heB
    obtain ⟨ha, hz⟩ := le_min_iff.mp heB'
    exact ⟨max_le hq0 (by linarith),
      le_min hqQ (le_min (by linarith) (by linarith))⟩

/-- A report cell requires one and the same order for every possible inventory. -/
def ReportRobust (C Q A Z ilo ihi q L H : ℝ) : Prop :=
  ∀ i : ℝ, ilo ≤ i → i ≤ ihi → RobustStep C Q A Z i q L H

/-- D6: the quantifiers are `∀ i, ∀ w` after a single common order is chosen. -/
theorem reportRobust_iff {C Q A Z ilo ihi q L H : ℝ}
    (hi : ilo ≤ ihi) (hLH : L ≤ H) :
    ReportRobust C Q A Z ilo ihi q L H ↔
      max 0 (A + H - ilo) ≤ q ∧
      q ≤ min Q (min (C - ihi) (Z + L - ihi)) := by
  constructor
  · intro h
    have hl := (robustStep_iff_menu hLH).mp (h ilo le_rfl hi)
    have hh := (robustStep_iff_menu hLH).mp (h ihi hi le_rfl)
    exact ⟨hl.1, hh.2⟩
  · rintro ⟨hlo, hhi⟩ i hil hih
    apply (robustStep_iff_menu hLH).mpr
    obtain ⟨hq0, hqA⟩ := max_le_iff.mp hlo
    obtain ⟨hqQ, hqCZ⟩ := le_min_iff.mp hhi
    obtain ⟨hqC, hqZ⟩ := le_min_iff.mp hqCZ
    exact ⟨max_le hq0 (by linarith),
      le_min hqQ (le_min (by linarith) (by linarith))⟩

/-- Existence of a common action is interval nonemptiness, not pointwise existence. -/
theorem common_order_exists_iff {C Q A Z ilo ihi L H : ℝ}
    (hi : ilo ≤ ihi) (hLH : L ≤ H) :
    (∃ q, ReportRobust C Q A Z ilo ihi q L H) ↔
      max 0 (A + H - ilo) ≤ min Q (min (C - ihi) (Z + L - ihi)) := by
  constructor
  · rintro ⟨q, hq⟩
    have h := (reportRobust_iff hi hLH).mp hq
    exact h.1.trans h.2
  · intro h
    exact ⟨max 0 (A + H - ilo), (reportRobust_iff hi hLH).mpr ⟨le_rfl, h⟩⟩

/-- Required observation width; capacity constraints can impose further restrictions. -/
theorem common_order_implies_width {C Q A Z ilo ihi q L H : ℝ}
    (hi : ilo ≤ ihi) (hLH : L ≤ H)
    (h : ReportRobust C Q A Z ilo ihi q L H) :
    (ihi - ilo) + (H - L) ≤ Z - A := by
  have hm := (reportRobust_iff hi hLH).mp h
  have hlo := (max_le_iff.mp hm.1).2
  have hhi := (le_min_iff.mp (le_min_iff.mp hm.2).2).2
  linarith

/-- The interval predecessor has an explicit order witness. -/
theorem viable_step_iff {C Q A Z i L H : ℝ} (hQ : 0 ≤ Q) (hLH : L ≤ H) :
    (0 ≤ i ∧ i ≤ C ∧ ∃ q, RobustStep C Q A Z i q L H) ↔
      A + H ≤ min C (Z + L) ∧
      max 0 (A + H - Q) ≤ i ∧ i ≤ min C (Z + L) := by
  constructor
  · rintro ⟨hi0, hiC, q, hq⟩
    have hm := (robustStep_iff_menu hLH).mp hq
    obtain ⟨hq0, hqA⟩ := max_le_iff.mp hm.1
    obtain ⟨hqQ, hqCZ⟩ := le_min_iff.mp hm.2
    obtain ⟨hqC, hqZ⟩ := le_min_iff.mp hqCZ
    exact ⟨le_min (by linarith) (by linarith),
      max_le hi0 (by linarith), le_min hiC (by linarith)⟩
  · rintro ⟨hgap, hlo, hhi⟩
    obtain ⟨hgC, hgZ⟩ := le_min_iff.mp hgap
    obtain ⟨hi0, hiA⟩ := max_le_iff.mp hlo
    obtain ⟨hiC, hiZ⟩ := le_min_iff.mp hhi
    refine ⟨hi0, hiC, max 0 (A + H - i), (robustStep_iff_menu hLH).mpr ?_⟩
    exact ⟨le_rfl, le_min (max_le hQ (by linarith))
      (le_min (max_le (by linarith) (by linarith))
        (max_le (by linarith) (by linarith)))⟩

/-- The chosen lower endpoint is safe whenever the predecessor inequalities hold. -/
theorem lower_order_safe {C Q A Z i L H : ℝ} (hQ : 0 ≤ Q) (hLH : L ≤ H)
    (hgap : A + H ≤ min C (Z + L))
    (hlo : max 0 (A + H - Q) ≤ i) (hhi : i ≤ min C (Z + L)) :
    RobustStep C Q A Z i (max 0 (A + H - i)) L H := by
  obtain ⟨hgC, hgZ⟩ := le_min_iff.mp hgap
  obtain ⟨_, hiA⟩ := max_le_iff.mp hlo
  obtain ⟨hiC, hiZ⟩ := le_min_iff.mp hhi
  apply (robustStep_iff_menu hLH).mpr
  exact ⟨le_rfl, le_min (max_le hQ (by linarith))
    (le_min (max_le (by linarith) (by linarith))
      (max_le (by linarith) (by linarith)))⟩

/-- Each period has nonempty, nonnegative depletion and a nonnegative order cap. -/
structure Period where
  Q : ℝ
  L : ℝ
  H : ℝ
  cap_nonneg : 0 ≤ Q
  depletion_nonneg : 0 ≤ L
  ordered : L ≤ H

structure Band where
  lo : ℝ
  hi : ℝ

/-- `none` means the viable set is empty; it never means universal permission. -/
def InBand : Option Band → ℝ → Prop
  | none, _ => False
  | some b, i => b.lo ≤ i ∧ i ≤ b.hi

/-- Terminal constraints, clipped to physical storage capacity. -/
def terminalBand (C A Z : ℝ) : Option Band :=
  if max 0 A ≤ min C Z then some ⟨max 0 A, min C Z⟩ else none

/-- Closed-form robust predecessor, with both kinds of emptiness handled explicitly. -/
def predecessor (C : ℝ) (p : Period) : Option Band → Option Band
  | none => none
  | some b =>
      let lo := max 0 (b.lo + p.H - p.Q)
      let hi := min C (b.hi + p.L)
      if b.lo + p.H ≤ hi ∧ lo ≤ hi then some ⟨lo, hi⟩ else none

/-- Backward calculation for any finite sequence of periods. -/
def backward (C A Z : ℝ) : List Period → Option Band
  | [] => terminalBand C A Z
  | p :: ps => predecessor C p (backward C A Z ps)

/-- A scenario policy: choose an order first, then a continuation after depletion.
The recursive type prevents the current order from reading current/future depletion. -/
def Policy : List Period → Type
  | [] => Unit
  | _ :: ps => ℝ × (ℝ → Policy ps)

/-- Direct trajectory semantics, independent of the backward interval calculation. -/
def PolicySafe (C A Z : ℝ) : (ps : List Period) → Policy ps → ℝ → Prop
  | [], _, i => 0 ≤ i ∧ i ≤ C ∧ A ≤ i ∧ i ≤ Z
  | p :: ps, π, i =>
      0 ≤ i ∧ i ≤ C ∧ 0 ≤ π.1 ∧ π.1 ≤ p.Q ∧ i + π.1 ≤ C ∧
      ∀ w : ℝ, p.L ≤ w → w ≤ p.H →
        PolicySafe C A Z ps (π.2 w) (i + π.1 - w)

/-- The lower endpoint order computed from the next viable band. -/
def lowerOrder (p : Period) (next : Option Band) (i : ℝ) : ℝ :=
  match next with
  | none => 0
  | some b => max 0 (b.lo + p.H - i)

/-- An explicit feedback policy, observing only inventory after previous depletion. -/
def feedback (C A Z : ℝ) : (ps : List Period) → ℝ → Policy ps
  | [], _ => ()
  | p :: ps, i =>
      let q := lowerOrder p (backward C A Z ps) i
      (q, fun w => feedback C A Z ps (i + q - w))

/-- Terminal clipping preserves exactly the original terminal and physical constraints. -/
theorem terminal_mem_iff {C A Z i : ℝ} :
    InBand (terminalBand C A Z) i ↔ 0 ≤ i ∧ i ≤ C ∧ A ≤ i ∧ i ≤ Z := by
  by_cases h : max 0 A ≤ min C Z
  · rw [terminalBand, if_pos h]
    simp only [InBand, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hi0, hiA⟩, hiC, hiZ⟩
      exact ⟨hi0, hiC, hiA, hiZ⟩
    · rintro ⟨hi0, hiC, hiA, hiZ⟩
      exact ⟨⟨hi0, hiA⟩, hiC, hiZ⟩
  · rw [terminalBand, if_neg h]
    simp only [InBand, false_iff]
    rintro ⟨hi0, hiC, hiA, hiZ⟩
    exact h ((max_le hi0 hiA).trans (le_min hiC hiZ))

/-- Closed-form predecessor equals the original existential/universal transition semantics. -/
theorem predecessor_mem_iff {C i : ℝ} (p : Period) (next : Option Band) :
    InBand (predecessor C p next) i ↔
      0 ≤ i ∧ i ≤ C ∧ ∃ q : ℝ,
        0 ≤ q ∧ q ≤ p.Q ∧ i + q ≤ C ∧
        ∀ w : ℝ, p.L ≤ w → w ≤ p.H → InBand next (i + q - w) := by
  cases next with
  | none =>
      simp only [predecessor, InBand, false_iff]
      rintro ⟨_, _, q, _, _, _, hnext⟩
      exact hnext p.L le_rfl p.ordered
  | some b =>
      have hcalc : InBand (predecessor C p (some b)) i ↔
          b.lo + p.H ≤ min C (b.hi + p.L) ∧
          max 0 (b.lo + p.H - p.Q) ≤ i ∧ i ≤ min C (b.hi + p.L) := by
        by_cases h : b.lo + p.H ≤ min C (b.hi + p.L) ∧
            max 0 (b.lo + p.H - p.Q) ≤ min C (b.hi + p.L)
        · simp only [predecessor, if_pos h, InBand]
          exact ⟨fun hm => ⟨h.1, hm⟩, fun hm => hm.2⟩
        · simp only [predecessor, if_neg h, InBand, false_iff]
          rintro ⟨hgap, hlo, hhi⟩
          exact h ⟨hgap, hlo.trans hhi⟩
      rw [hcalc, ← viable_step_iff p.cap_nonneg p.ordered]
      constructor
      · rintro ⟨hi0, hiC, q, hq⟩
        have hend := hq p.L le_rfl p.ordered
        exact ⟨hi0, hiC, q, hend.1, hend.2.1, hend.2.2.1,
          fun w hwL hwH => (hq w hwL hwH).2.2.2⟩
      · rintro ⟨hi0, hiC, q, hq0, hqQ, hqC, hnext⟩
        exact ⟨hi0, hiC, q,
          fun w hwL hwH => ⟨hq0, hqQ, hqC, hnext w hwL hwH⟩⟩

/-- The closed-form lower order is a constructive predecessor witness. -/
theorem predecessor_lower_safe {C i : ℝ} {p : Period} {next : Option Band}
    (h : InBand (predecessor C p next) i) :
    0 ≤ i ∧ i ≤ C ∧
      0 ≤ lowerOrder p next i ∧ lowerOrder p next i ≤ p.Q ∧
      i + lowerOrder p next i ≤ C ∧
      ∀ w : ℝ, p.L ≤ w → w ≤ p.H →
        InBand next (i + lowerOrder p next i - w) := by
  have hm := (predecessor_mem_iff p next).mp h
  cases next with
  | none => simp only [predecessor, InBand] at h
  | some b =>
      rcases hm with ⟨hi0, hiC, q, hq0, hqQ, hqC, hnext⟩
      have hrobust : RobustStep C p.Q b.lo b.hi i q p.L p.H :=
        fun w hwL hwH => ⟨hq0, hqQ, hqC, hnext w hwL hwH⟩
      have hv := (viable_step_iff p.cap_nonneg p.ordered).mp ⟨hi0, hiC, q, hrobust⟩
      have hs := lower_order_safe p.cap_nonneg p.ordered hv.1 hv.2.1 hv.2.2
      have hend := hs p.L le_rfl p.ordered
      exact ⟨hi0, hiC, hend.1, hend.2.1, hend.2.2.1,
        fun w hwL hwH => (hs w hwL hwH).2.2.2⟩

/-- D5 sufficiency, for an arbitrary finite horizon: the explicit feedback policy is safe. -/
theorem feedback_safe {C A Z : ℝ} {ps : List Period} {i : ℝ}
    (h : InBand (backward C A Z ps) i) :
    PolicySafe C A Z ps (feedback C A Z ps i) i := by
  induction ps generalizing i with
  | nil => exact terminal_mem_iff.mp h
  | cons p ps ih =>
      have hs := predecessor_lower_safe h
      rcases hs with ⟨hi0, hiC, hq0, hqQ, hqC, hnext⟩
      refine ⟨hi0, hiC, hq0, hqQ, hqC, ?_⟩
      intro w hwL hwH
      exact ih (hnext w hwL hwH)

/-- D5 necessity: even an arbitrary history-dependent nonanticipative policy must lie
in the computed viable band. Rectangular per-period uncertainty is built into PolicySafe. -/
theorem policy_implies_member {C A Z : ℝ} {ps : List Period}
    {π : Policy ps} {i : ℝ} (h : PolicySafe C A Z ps π i) :
    InBand (backward C A Z ps) i := by
  induction ps generalizing i with
  | nil => exact terminal_mem_iff.mpr h
  | cons p ps ih =>
      rcases h with ⟨hi0, hiC, hq0, hqQ, hqC, hnext⟩
      apply (predecessor_mem_iff p (backward C A Z ps)).mpr
      refine ⟨hi0, hiC, π.1, hq0, hqQ, hqC, ?_⟩
      intro w hwL hwH
      exact ih (hnext w hwL hwH)

/-- D5 exactness over all finite horizons, including zero periods and empty viable bands. -/
theorem finite_horizon_iff {C A Z : ℝ} {ps : List Period} {i : ℝ} :
    (∃ π : Policy ps, PolicySafe C A Z ps π i) ↔ InBand (backward C A Z ps) i := by
  constructor
  · rintro ⟨π, hπ⟩
    exact policy_implies_member hπ
  · intro h
    exact ⟨feedback C A Z ps i, feedback_safe h⟩

/-- Every admissible first order, not just the constructed lower endpoint, has a
nonanticipative continuation exactly when it satisfies the next viable-band menu. -/
theorem first_order_extends_iff {C A Z i q : ℝ} {p : Period} {ps : List Period}
    {b : Band} (hband : backward C A Z ps = some b) :
    (∃ κ : ℝ → Policy ps, PolicySafe C A Z (p :: ps) (q, κ) i) ↔
      0 ≤ i ∧ i ≤ C ∧ OrderMenu C p.Q b.lo b.hi i q p.L p.H := by
  constructor
  · rintro ⟨κ, hi0, hiC, hq0, hqQ, hqC, hnext⟩
    refine ⟨hi0, hiC, (robustStep_iff_menu p.ordered).mp ?_⟩
    intro w hwL hwH
    have hn := policy_implies_member (hnext w hwL hwH)
    rw [hband] at hn
    exact ⟨hq0, hqQ, hqC, hn⟩
  · rintro ⟨hi0, hiC, hmenu⟩
    have hs := (robustStep_iff_menu p.ordered).mpr hmenu
    have hend := hs p.L le_rfl p.ordered
    refine ⟨fun w => feedback C A Z ps (i + q - w),
      hi0, hiC, hend.1, hend.2.1, hend.2.2.1, ?_⟩
    intro w hwL hwH
    apply feedback_safe
    rw [hband]
    exact (hs w hwL hwH).2.2.2

/-- Valid narrowing preserves a previously robust action under unchanged physical rules. -/
theorem demand_narrowing {C Q A Z i q L H L' H' : ℝ}
    (h : RobustStep C Q A Z i q L H) (hL : L ≤ L') (hH : H' ≤ H)
    (hNew : L' ≤ H') :
    L' ≤ H' ∧ RobustStep C Q A Z i q L' H' := by
  refine ⟨hNew, ?_⟩
  intro w hwL hwH
  exact h w (hL.trans hwL) (hwH.trans hH)

/-! ## Reuse of a revalidated finite-horizon boundary -/

/-- Evaluate an unchanged earlier segment from a supplied later band.
`none` remains the empty viable set; it is never a permission. -/
def backwardFrom (C : ℝ) (boundary : Option Band) : List Period → Option Band
  | [] => boundary
  | p :: ps => predecessor C p (backwardFrom C boundary ps)

/-- Dynamic-programming decomposition at any finite cut. -/
theorem backward_append (C A Z : ℝ) (earlier later : List Period) :
    backward C A Z (earlier ++ later) =
    backwardFrom C (backward C A Z later) earlier := by
  induction earlier with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, backward, backwardFrom, ih]

/-- A verified current suffix band suffices; its derivation need not be
reexecuted when all relevant later inputs remain unchanged. -/
theorem backward_cached_suffix {C A Z : ℝ} (earlier later : List Period)
    {cached : Option Band} (hc : cached = backward C A Z later) :
    backward C A Z (earlier ++ later) = backwardFrom C cached earlier := by
  rw [hc, backward_append]

/-- Early-stop rule: once a recomputed later band equals the previous band,
every unchanged earlier segment gives exactly the same band. This theorem
does not prove that any particular cache or invalidation detector is correct. -/
theorem backward_prefix_reuse {C A Z A' Z' : ℝ} {oldLater newLater : List Period}
    (hsame : backward C A Z oldLater = backward C A' Z' newLater)
    (earlier : List Period) :
    backward C A Z (earlier ++ oldLater) = backward C A' Z' (earlier ++ newLater) := by
  rw [backward_append, backward_append, hsame]

/-- Equality of the revalidated boundary preserves existence of an arbitrary
nonanticipative safe policy, not just the computed feedback policy. -/
theorem viability_prefix_reuse {C A Z A' Z' i : ℝ} {oldLater newLater : List Period}
    (hsame : backward C A Z oldLater = backward C A' Z' newLater)
    (earlier : List Period) :
    (∃ π : Policy (earlier ++ oldLater), PolicySafe C A Z (earlier ++ oldLater) π i) ↔
    (∃ π : Policy (earlier ++ newLater), PolicySafe C A' Z' (earlier ++ newLater) π i) := by
  simp only [finite_horizon_iff, backward_prefix_reuse hsame earlier]

/-- Equality of the revalidated suffix and unchanged earlier segment preserve
the entire first-order menu, including the empty-suffix-band case. -/
theorem first_order_prefix_reuse {C A Z A' Z' i q : ℝ} {p : Period}
    {oldLater newLater : List Period}
    (hsame : backward C A Z oldLater = backward C A' Z' newLater)
    (earlier : List Period) :
    (∃ κ : ℝ → Policy (earlier ++ oldLater),
      PolicySafe C A Z (p :: (earlier ++ oldLater)) (q, κ) i) ↔
    (∃ κ : ℝ → Policy (earlier ++ newLater),
      PolicySafe C A' Z' (p :: (earlier ++ newLater)) (q, κ) i) := by
  have hb := backward_prefix_reuse hsame earlier
  cases hOld : backward C A Z (earlier ++ oldLater) with
  | none =>
      have hNew : backward C A' Z' (earlier ++ newLater) = none := by
        rw [← hb, hOld]
      constructor
      · rintro ⟨κ, hκ⟩
        have hm := policy_implies_member hκ
        simp only [backward, hOld, predecessor, InBand] at hm
      · rintro ⟨κ, hκ⟩
        have hm := policy_implies_member hκ
        simp only [backward, hNew, predecessor, InBand] at hm
  | some b =>
      have hNew : backward C A' Z' (earlier ++ newLater) = some b := by
        rw [← hb, hOld]
      rw [first_order_extends_iff hOld, first_order_extends_iff hNew]

/-! ## Exact examples and counterexamples -/

theorem forecast_budget_example : ErrorBudget 80 50 0 45 105 5 = 20 := by
  norm_num [ErrorBudget]

theorem twenty_units_of_error_suffice : RobustStep 160 80 0 45 80 50 85 130 := by
  apply (robustStep_iff_menu (by norm_num : (85 : ℝ) ≤ 130)).mpr
  norm_num [OrderMenu]

/-- A point-forecast order can fail the permitted uncertainty envelope. -/
theorem point_forecast_order_not_robust : ¬ RobustStep 160 80 0 45 80 20 90 125 := by
  rw [robustStep_iff_menu (by norm_num : (90 : ℝ) ≤ 125)]
  norm_num [OrderMenu]

theorem report_width_one_has_common_order : ReportRobust 10 6 0 3 2 3 4 4 6 := by
  apply (reportRobust_iff (by norm_num : (2 : ℝ) ≤ 3)
    (by norm_num : (4 : ℝ) ≤ 6)).mpr
  norm_num

/-- Widening the report by one unit destroys every common order. -/
theorem report_width_two_has_no_common_order :
    ¬ ∃ q : ℝ, ReportRobust 10 6 0 3 2 4 q 4 6 := by
  rw [common_order_exists_iff (by norm_num : (2 : ℝ) ≤ 4)
    (by norm_num : (4 : ℝ) ≤ 6)]
  norm_num

/-- Nevertheless every exact inventory in that report admits an order if observed. -/
theorem report_width_two_pointwise_feasible :
    ∀ i : ℝ, 2 ≤ i → i ≤ 4 → ∃ q : ℝ, RobustStep 10 6 0 3 i q 4 6 := by
  intro i hil hih
  refine ⟨6 - i, (robustStep_iff_menu (by norm_num : (4 : ℝ) ≤ 6)).mpr ?_⟩
  constructor
  · exact max_le (by linarith) (by linarith)
  · exact le_min (by linarith) (le_min (by linarith) (by linarith))

def firstPeriod : Period := ⟨6, 2, 6, by norm_num, by norm_num, by norm_num⟩
def secondPeriod : Period := ⟨6, 4, 6, by norm_num, by norm_num, by norm_num⟩

/-- Two-stage feedback succeeds where no initially fixed pair can succeed. -/
theorem adaptive_two_period_policy_exists :
    ∃ π : Policy [firstPeriod, secondPeriod],
      PolicySafe 10 0 2 [firstPeriod, secondPeriod] π 4 := by
  apply finite_horizon_iff.mpr
  norm_num [backward, predecessor, terminalBand, InBand, firstPeriod, secondPeriod]

/-- The constructed initial action is two units; the later action uses realized inventory. -/
theorem adaptive_first_order_is_two :
    (feedback 10 0 2 [firstPeriod, secondPeriod] 4).1 = 2 := by
  norm_num [feedback, lowerOrder, backward, predecessor, terminalBand, firstPeriod, secondPeriod]

/-- Impossibility already follows from terminal stock, before adding capacity constraints. -/
theorem no_fixed_two_period_orders :
    ¬ ∃ q₁ q₂ : ℝ, ∀ w₁ : ℝ, 2 ≤ w₁ → w₁ ≤ 6 →
      ∀ w₂ : ℝ, 4 ≤ w₂ → w₂ ≤ 6 →
        0 ≤ 4 + q₁ + q₂ - w₁ - w₂ ∧ 4 + q₁ + q₂ - w₁ - w₂ ≤ 2 := by
  rintro ⟨q₁, q₂, h⟩
  have hlo := h 2 (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
  have hhi := h 6 (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
  linarith [hlo.2, hhi.1]

/-- Ordering five is safe today, but the allowed depletion two leaves an unviable state seven. -/
theorem myopic_order_counterexample :
    RobustStep 10 6 0 10 4 5 2 6 ∧
      ¬ InBand (backward 10 0 2 [secondPeriod]) (4 + 5 - 2) := by
  constructor
  · apply (robustStep_iff_menu (by norm_num : (2 : ℝ) ≤ 6)).mpr
    norm_num [OrderMenu]
  · norm_num [backward, predecessor, terminalBand, InBand, secondPeriod]

/-! ## Executable one-step checker and its real-valued specification -/

/-- Physical and nonempty-envelope conditions for the one-step model. -/
def ModelValid (C Q A Z i L H : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ Q ∧ 0 ≤ i ∧ i ≤ C ∧
  0 ≤ A ∧ A ≤ Z ∧ Z ≤ C ∧ 0 ≤ L ∧ L ≤ H

/-- Exact executable rational checker. Invalid models, including empty uncertainty
or target intervals, are rejected before a robust permission can be returned. -/
def checkOrder (C Q A Z i q L H : ℚ) : Bool :=
  decide ((0 ≤ C ∧ 0 ≤ Q ∧ 0 ≤ i ∧ i ≤ C ∧
    0 ≤ A ∧ A ≤ Z ∧ Z ≤ C ∧ 0 ≤ L ∧ L ≤ H) ∧
    (max 0 (A + H - i) ≤ q ∧ q ≤ min Q (min (C - i) (Z + L - i))))

/-- The running rational Boolean checker is exact for the original real universal
specification at rational inputs; this is not merely a second syntactic checker. -/
theorem checkOrder_correct (C Q A Z i q L H : ℚ) :
    checkOrder C Q A Z i q L H = true ↔
      ModelValid (C : ℝ) Q A Z i L H ∧
      RobustStep (C : ℝ) Q A Z i q L H := by
  have hcast : checkOrder C Q A Z i q L H = true ↔
      ModelValid (C : ℝ) Q A Z i L H ∧
      OrderMenu (C : ℝ) Q A Z i q L H := by
    unfold checkOrder ModelValid OrderMenu
    simp only [decide_eq_true_eq]
    norm_cast
  rw [hcast]
  constructor
  · rintro ⟨hvalid, hmenu⟩
    exact ⟨hvalid, (robustStep_iff_menu hvalid.2.2.2.2.2.2.2.2).mpr hmenu⟩
  · rintro ⟨hvalid, hrobust⟩
    exact ⟨hvalid, (robustStep_iff_menu hvalid.2.2.2.2.2.2.2.2).mp hrobust⟩

/-- Kernel reduction of the actual executable checker on an admissible order. -/
theorem checkOrder_accepts_example : checkOrder 160 80 0 45 80 50 85 130 = true := by
  decide +kernel

/-- Kernel reduction rejects the point-forecast order under the declared envelope. -/
theorem checkOrder_rejects_example : checkOrder 160 80 0 45 80 20 90 125 = false := by
  decide +kernel

end

end GrayZone.Logistics
