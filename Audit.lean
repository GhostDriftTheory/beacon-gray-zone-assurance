import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit: joint uncertainty and the required evidence budget

This file formalizes the quantitative model D1--D2 from the v4 research.
`Robust` quantifies over the original two-dimensional uncertainty set; `Check`
is a separately defined finite system of inequalities.  The equivalence is
proved over all real parameters, not by finite enumeration.

This is an abstract quantitative diagnostic.  It does not encode audit
standards, qualitative materiality, evidence authenticity, or audit opinions.
-/

namespace GrayZone.Audit

noncomputable section

/-- A nonnegative joint envelope.  When `U,V,B ≥ 0`, it contains `(0,0)`. -/
def World (U V B x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ U ∧ 0 ≤ y ∧ y ≤ V ∧ x + y ≤ B

/-- Individual, net, and non-offsetting quantitative conditions. -/
def PointSafe (c₁ c₂ M₁ M₂ N G x y : ℝ) : Prop :=
  |x - c₁| ≤ M₁ ∧ |y - c₂| ≤ M₂ ∧
    |x + y - c₁ - c₂| ≤ N ∧ |x - c₁| + |y - c₂| ≤ G

/-- Original universally quantified specification. -/
def Robust (U V B c₁ c₂ M₁ M₂ N G : ℝ) : Prop :=
  ∀ x y, World U V B x y → PointSafe c₁ c₂ M₁ M₂ N G x y

/-- The independently specified exact finite counterpart of `Robust`. -/
def Check (U V B c₁ c₂ M₁ M₂ N G : ℝ) : Prop :=
  min U B - M₁ ≤ c₁ ∧ c₁ ≤ M₁ ∧
  min V B - M₂ ≤ c₂ ∧ c₂ ≤ M₂ ∧
  min (U + V) B - N ≤ c₁ + c₂ ∧ c₁ + c₂ ≤ N ∧
  min (U + V) B - (c₁ + c₂) ≤ G ∧ c₁ + c₂ ≤ G ∧
  min U B - c₁ + c₂ ≤ G ∧ min V B + c₁ - c₂ ≤ G

lemma abs_add_abs_le_iff (u v g : ℝ) :
    |u| + |v| ≤ g ↔
      u + v ≤ g ∧ -u - v ≤ g ∧ u - v ≤ g ∧ -u + v ≤ g := by
  constructor
  · intro h
    have hu := le_abs_self u
    have hnu := neg_le_abs u
    have hv := le_abs_self v
    have hnv := neg_le_abs v
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hpp, hnn, hpn, hnp⟩
    rcases le_total 0 u with hu | hu <;>
      rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]
      exact hpp
    · rw [abs_of_nonneg hu, abs_of_nonpos hv]
      linarith
    · rw [abs_of_nonpos hu, abs_of_nonneg hv]
      linarith
    · rw [abs_of_nonpos hu, abs_of_nonpos hv]
      linarith

lemma world_zero {U V B : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    World U V B 0 0 := by
  exact ⟨le_rfl, hU, le_rfl, hV, by simpa using hB⟩

lemma world_left {U V B : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    World U V B (min U B) 0 := by
  exact ⟨le_min hU hB, min_le_left _ _, le_rfl, hV,
    by rw [add_zero]; exact min_le_right U B⟩

lemma world_right {U V B : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    World U V B 0 (min V B) := by
  exact ⟨le_rfl, hU, le_min hV hB, min_le_left _ _,
    by rw [zero_add]; exact min_le_right V B⟩

/-- A feasible point attaining the maximum total impact. -/
lemma world_sum {U V B : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    World U V B (min U B) (min (U + V) B - min U B) := by
  have ham : min U B ≤ min (U + V) B :=
    min_le_min (by linarith) le_rfl
  have hmU := min_le_left (U + V) B
  have hmB := min_le_right (U + V) B
  refine ⟨le_min hU hB, min_le_left _ _, by linarith, ?_, by linarith⟩
  by_cases h : U ≤ B
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    linarith

/-- D1: the exact menu of candidates satisfying all four diagnostics. -/
theorem robust_iff_check {U V B c₁ c₂ M₁ M₂ N G : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    Robust U V B c₁ c₂ M₁ M₂ N G ↔ Check U V B c₁ c₂ M₁ M₂ N G := by
  constructor
  · intro h
    have hz := h 0 0 (world_zero hU hV hB)
    have hl := h (min U B) 0 (world_left hU hV hB)
    have hr := h 0 (min V B) (world_right hU hV hB)
    have hs := h (min U B) (min (U + V) B - min U B) (world_sum hU hV hB)
    rcases hz with ⟨hz₁, hz₂, hzN, hzG⟩
    rcases hl with ⟨hl₁, _, _, hlG⟩
    rcases hr with ⟨_, hr₂, _, hrG⟩
    rcases hs with ⟨_, _, hsN, hsG⟩
    have hz₁' := abs_le.mp hz₁
    have hz₂' := abs_le.mp hz₂
    have hzN' := abs_le.mp hzN
    have hl₁' := abs_le.mp hl₁
    have hr₂' := abs_le.mp hr₂
    have hsN' := abs_le.mp hsN
    have hzG' := (abs_add_abs_le_iff _ _ _).mp hzG
    have hlG' := (abs_add_abs_le_iff _ _ _).mp hlG
    have hrG' := (abs_add_abs_le_iff _ _ _).mp hrG
    have hsG' := (abs_add_abs_le_iff _ _ _).mp hsG
    dsimp [Check]
    exact ⟨by linarith only [hl₁'.2], by linarith only [hz₁'.1],
      by linarith only [hr₂'.2], by linarith only [hz₂'.1],
      by linarith only [hsN'.2], by linarith only [hzN'.1],
      by linarith only [hsG'.1], by linarith only [hzG'.2.1],
      by linarith only [hlG'.2.2.1], by linarith only [hrG'.2.2.2]⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ x y
      ⟨hx0, hxU, hy0, hyV, hxyB⟩
    have hxa : x ≤ min U B := le_min hxU (by linarith)
    have hyb : y ≤ min V B := le_min hyV (by linarith)
    have hxym : x + y ≤ min (U + V) B :=
      le_min (add_le_add hxU hyV) hxyB
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
      abs_le.mpr ⟨?_, ?_⟩, (abs_add_abs_le_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      linarith

/-- A valid candidate for a wider joint budget remains valid at every narrower one. -/
theorem robust_mono_budget {U V B₁ B₂ c₁ c₂ M₁ M₂ N G : ℝ}
    (hB : B₁ ≤ B₂) (h : Robust U V B₂ c₁ c₂ M₁ M₂ N G) :
    Robust U V B₁ c₁ c₂ M₁ M₂ N G := by
  rintro x y ⟨hx0, hxU, hy0, hyV, hxy⟩
  exact h x y ⟨hx0, hxU, hy0, hyV, hxy.trans hB⟩

/-- If the independent rectangle already passes, no joint certificate is needed
for this quantitative decision.  Other evidence duties are outside this claim. -/
theorem joint_certificate_unnecessary {U V B c₁ c₂ M₁ M₂ N G : ℝ}
    (hbox : Robust U V (U + V) c₁ c₂ M₁ M₂ N G) :
    Robust U V B c₁ c₂ M₁ M₂ N G := by
  rintro x y ⟨hx0, hxU, hy0, hyV, _⟩
  exact hbox x y ⟨hx0, hxU, hy0, hyV, add_le_add hxU hyV⟩

/-- A redundant individual cap imposes no extra restriction on the normalized budget. -/
def BudgetCap (total K T : ℝ) : ℝ := if K ≤ T then total else T

def budgetStar (U V c₁ c₂ M₁ M₂ N G : ℝ) : ℝ :=
  min (BudgetCap (U + V) U (min (c₁ + M₁) (G + c₁ - c₂)))
    (min (BudgetCap (U + V) V (min (c₂ + M₂) (G + c₂ - c₁)))
      (BudgetCap (U + V) (U + V) (min (c₁ + c₂ + N) (c₁ + c₂ + G))))

lemma min_le_iff_budget_cap {total K T B : ℝ} (hB : B ≤ total) :
    min K B ≤ T ↔ B ≤ BudgetCap total K T := by
  unfold BudgetCap
  split_ifs with h
  · exact ⟨fun _ => hB, fun _ => (min_le_left _ _).trans h⟩
  · constructor
    · intro hm
      exact (min_le_iff.mp hm).resolve_left h
    · intro hb
      exact (min_le_right _ _).trans hb

/-- D2: invert the exact diagnostic to obtain the largest admissible joint budget.

The `Robust ... 0 ...` premise is indispensable: even zero uncertainty need not
make an unsuitable candidate acceptable.  The statement is relative to this
specific evidence language, not a minimality claim about all audit procedures.
-/
theorem robust_iff_zero_and_budget {U V B c₁ c₂ M₁ M₂ N G : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) (hBmax : B ≤ U + V) :
    Robust U V B c₁ c₂ M₁ M₂ N G ↔
      Robust U V 0 c₁ c₂ M₁ M₂ N G ∧ B ≤ budgetStar U V c₁ c₂ M₁ M₂ N G := by
  constructor
  · intro h
    refine ⟨robust_mono_budget hB h, ?_⟩
    rcases (robust_iff_check hU hV hB).mp h with
      ⟨h₁, _, h₃, _, h₅, _, h₇, _, h₉, h₁₀⟩
    dsimp [budgetStar]
    apply le_min
    · apply (min_le_iff_budget_cap hBmax).mp
      exact le_min (by linarith) (by linarith)
    · apply le_min
      · apply (min_le_iff_budget_cap hBmax).mp
        exact le_min (by linarith) (by linarith)
      · apply (min_le_iff_budget_cap hBmax).mp
        exact le_min (by linarith) (by linarith)
  · rintro ⟨hzero, hb⟩
    have hz := (robust_iff_check hU hV (le_refl 0)).mp hzero
    rcases hz with ⟨_, h₂, _, h₄, _, h₆, _, h₈, _, _⟩
    rcases le_min_iff.mp hb with ⟨hb₁, hbrest⟩
    rcases le_min_iff.mp hbrest with ⟨hb₂, hbm⟩
    have ht₁ := (min_le_iff_budget_cap hBmax).mpr hb₁
    have ht₂ := (min_le_iff_budget_cap hBmax).mpr hb₂
    have htm := (min_le_iff_budget_cap hBmax).mpr hbm
    rcases le_min_iff.mp ht₁ with ⟨h₁, h₉⟩
    rcases le_min_iff.mp ht₂ with ⟨h₃, h₁₀⟩
    rcases le_min_iff.mp htm with ⟨h₅, h₇⟩
    apply (robust_iff_check hU hV hB).mpr
    exact ⟨by linarith, h₂, by linarith, h₄, by linarith, h₆,
      by linarith, h₈, by linarith, by linarith⟩

lemma budget_cap_nonneg {total K T : ℝ} (htotal : 0 ≤ total) (hT : 0 ≤ T) :
    0 ≤ BudgetCap total K T := by
  unfold BudgetCap
  split_ifs <;> assumption

/-- A passing zero-budget candidate has a feasible normalized maximum budget. -/
theorem budget_star_bounds {U V c₁ c₂ M₁ M₂ N G : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hzero : Robust U V 0 c₁ c₂ M₁ M₂ N G) :
    0 ≤ budgetStar U V c₁ c₂ M₁ M₂ N G ∧
      budgetStar U V c₁ c₂ M₁ M₂ N G ≤ U + V := by
  have hc := (robust_iff_check hU hV (le_refl 0)).mp hzero
  dsimp [Check] at hc
  simp only [min_eq_right hU, min_eq_right hV,
    min_eq_right (add_nonneg hU hV)] at hc
  rcases hc with ⟨h₁, _, h₃, _, h₅, _, h₇, _, h₉, h₁₀⟩
  constructor
  · dsimp [budgetStar]
    apply le_min
    · apply budget_cap_nonneg (add_nonneg hU hV)
      exact le_min (by linarith) (by linarith)
    · apply le_min
      · apply budget_cap_nonneg (add_nonneg hU hV)
        exact le_min (by linarith) (by linarith)
      · apply budget_cap_nonneg (add_nonneg hU hV)
        exact le_min (by linarith) (by linarith)
  · have hm : BudgetCap (U + V) (U + V)
        (min (c₁ + c₂ + N) (c₁ + c₂ + G)) ≤ U + V := by
      unfold BudgetCap
      split_ifs with h
      · exact le_rfl
      · exact le_of_lt (lt_of_not_ge h)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans hm)

/-- The inverse threshold is attained and dominates every other admissible budget. -/
theorem largest_budget {U V c₁ c₂ M₁ M₂ N G : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hzero : Robust U V 0 c₁ c₂ M₁ M₂ N G) :
    Robust U V (budgetStar U V c₁ c₂ M₁ M₂ N G) c₁ c₂ M₁ M₂ N G ∧
      ∀ B, 0 ≤ B → B ≤ U + V → Robust U V B c₁ c₂ M₁ M₂ N G →
        B ≤ budgetStar U V c₁ c₂ M₁ M₂ N G := by
  have hb := budget_star_bounds hU hV hzero
  constructor
  · exact (robust_iff_zero_and_budget hU hV hb.1 hb.2).mpr ⟨hzero, le_rfl⟩
  · intro B hB hBmax h
    exact ((robust_iff_zero_and_budget hU hV hB hBmax).mp h).2

/-- Losing a justified joint constraint can remove a quantitatively valid candidate. -/
theorem joint_retains_candidate :
    Robust 6 6 6 0 0 6 6 6 6 ∧ ¬ Robust 6 6 12 0 0 6 6 6 6 := by
  constructor
  · apply (robust_iff_check (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [Check]
  · intro h
    have hx := h 6 6 (by norm_num [World])
    norm_num [PointSafe] at hx

/-- Net offsetting alone does not establish individual or non-offsetting safety. -/
theorem offset_is_insufficient :
    |(6 : ℝ) + 0 - 0 - 6| ≤ 5 ∧ ¬ PointSafe 0 6 5 5 5 10 6 0 := by
  norm_num [PointSafe]

/-- The inverse bound alone is insufficient if the zero-uncertainty candidate fails. -/
theorem zero_budget_guard_is_necessary :
    (0 : ℝ) ≤ budgetStar 0 0 1 0 0 0 100 100 ∧
      ¬ Robust 0 0 0 1 0 0 0 100 100 := by
  constructor
  · norm_num [budgetStar, BudgetCap]
  · intro h
    have hx := h 0 0 (by norm_num [World])
    norm_num [PointSafe] at hx

theorem budget_example {B : ℝ} (hB : 0 ≤ B) (hBmax : B ≤ 12) :
    Robust 6 6 B 0 0 6 6 6 6 ↔ B ≤ 6 := by
  have hzero : Robust 6 6 0 0 0 6 6 6 6 := by
    apply (robust_iff_check (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [Check]
  rw [robust_iff_zero_and_budget (by norm_num) (by norm_num) hB (by linarith)]
  norm_num [hzero, budgetStar, BudgetCap]

end

/-- Rational counterpart used by the executable checker; all arithmetic is exact. -/
abbrev RationalCheck (U V B c₁ c₂ M₁ M₂ N G : ℚ) : Prop :=
  min U B - M₁ ≤ c₁ ∧ c₁ ≤ M₁ ∧
  min V B - M₂ ≤ c₂ ∧ c₂ ≤ M₂ ∧
  min (U + V) B - N ≤ c₁ + c₂ ∧ c₁ + c₂ ≤ N ∧
  min (U + V) B - (c₁ + c₂) ≤ G ∧ c₁ + c₂ ≤ G ∧
  min U B - c₁ + c₂ ≤ G ∧ min V B + c₁ - c₂ ≤ G

/-- Exact rational decision procedure, including all declared nonnegative guards.
This checks the quantitative model, not evidence authenticity or audit authority. -/
def checkAudit (U V B c₁ c₂ M₁ M₂ N G : ℚ) : Bool :=
  decide
    (0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ B ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ N ∧ 0 ≤ G ∧
      RationalCheck U V B c₁ c₂ M₁ M₂ N G)

lemma rationalCheck_cast (U V B c₁ c₂ M₁ M₂ N G : ℚ) :
    RationalCheck U V B c₁ c₂ M₁ M₂ N G ↔
      Check (U : ℝ) (V : ℝ) (B : ℝ) (c₁ : ℝ) (c₂ : ℝ)
        (M₁ : ℝ) (M₂ : ℝ) (N : ℝ) (G : ℝ) := by
  unfold RationalCheck Check
  norm_cast

/-- The executable check returns true exactly when its input guards hold and the
original universally quantified real specification holds.  No floating-point or
external solver result is trusted in this refinement. -/
theorem checkAudit_correct (U V B c₁ c₂ M₁ M₂ N G : ℚ) :
    checkAudit U V B c₁ c₂ M₁ M₂ N G = true ↔
      0 ≤ (U : ℝ) ∧ 0 ≤ (V : ℝ) ∧ 0 ≤ (B : ℝ) ∧
      0 ≤ (M₁ : ℝ) ∧ 0 ≤ (M₂ : ℝ) ∧ 0 ≤ (N : ℝ) ∧ 0 ≤ (G : ℝ) ∧
      Robust (U : ℝ) (V : ℝ) (B : ℝ) (c₁ : ℝ) (c₂ : ℝ)
        (M₁ : ℝ) (M₂ : ℝ) (N : ℝ) (G : ℝ) := by
  unfold checkAudit
  rw [decide_eq_true_eq]
  simp only [Rat.cast_nonneg]
  constructor
  · rintro ⟨hU, hV, hB, hM₁, hM₂, hN, hG, hc⟩
    refine ⟨hU, hV, hB, hM₁, hM₂, hN, hG, ?_⟩
    apply (robust_iff_check (Rat.cast_nonneg.mpr hU)
      (Rat.cast_nonneg.mpr hV) (Rat.cast_nonneg.mpr hB)).mpr
    exact (rationalCheck_cast U V B c₁ c₂ M₁ M₂ N G).mp hc
  · rintro ⟨hU, hV, hB, hM₁, hM₂, hN, hG, hr⟩
    refine ⟨hU, hV, hB, hM₁, hM₂, hN, hG, ?_⟩
    apply (rationalCheck_cast U V B c₁ c₂ M₁ M₂ N G).mpr
    exact (robust_iff_check (Rat.cast_nonneg.mpr hU)
      (Rat.cast_nonneg.mpr hV) (Rat.cast_nonneg.mpr hB)).mp hr

theorem checkAudit_joint_example : checkAudit 6 6 6 0 0 6 6 6 6 = true := by
  decide +kernel

theorem checkAudit_box_example : checkAudit 6 6 12 0 0 6 6 6 6 = false := by
  decide +kernel

end GrayZone.Audit
