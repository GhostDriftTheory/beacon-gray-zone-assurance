import GrayZone.Core
import GrayZone.Audit
import GrayZone.Logistics
import GrayZone.Beacon
import Lean.Util.CollectAxioms

/-!
# Gray-zone assurance: connected contract and proof audit

This entry point connects the independently specified domain guarantees to the
published recurrence, non-vacuous assurance, evidence retention and scoped duties.
It also checks transitive axioms of every safe declaration in this project.
-/

namespace GrayZone

noncomputable section

/-- Connect the audit checker to the common, explicitly non-vacuous semantics. -/
theorem audit_guaranteed_iff {U V B c₁ c₂ M₁ M₂ N G : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) :
    Core.Guaranteed {w : ℝ × ℝ | Audit.World U V B w.1 w.2}
      (fun c w => Audit.PointSafe c.1 c.2 M₁ M₂ N G w.1 w.2) (c₁, c₂) ↔
      Audit.Check U V B c₁ c₂ M₁ M₂ N G := by
  constructor
  · intro h
    apply (Audit.robust_iff_check hU hV hB).mp
    intro x y hw
    exact h.2 (x, y) hw
  · intro h
    refine ⟨⟨(0, 0), ?_⟩, ?_⟩
    · exact ⟨le_rfl, hU, le_rfl, hV, by simpa using hB⟩
    · intro w hw
      exact (Audit.robust_iff_check hU hV hB).mpr h w.1 w.2 hw

theorem logistics_guaranteed_iff {C Q A Z i q L H : ℝ} (hLH : L ≤ H) :
    Core.Guaranteed {w : ℝ | L ≤ w ∧ w ≤ H}
      (fun order w => Logistics.StepSafe C Q A Z i order w) q ↔
      Logistics.OrderMenu C Q A Z i q L H := by
  constructor
  · intro h
    exact (Logistics.robustStep_iff_menu hLH).mp (fun w hl hh => h.2 w ⟨hl, hh⟩)
  · intro h
    exact ⟨⟨L, le_rfl, hLH⟩,
      fun w hw => (Logistics.robustStep_iff_menu hLH).mpr h w hw.1 hw.2⟩

/-- The complete four-way semantic output; no Boolean test of arbitrary worlds is assumed. -/
def observation {W A : Type*} (worlds : Set W) (good : A → W → Prop) :
    Prop × ((A → Prop) × (A → Prop)) :=
  (worlds.Nonempty, (fun a => Core.Guaranteed worlds good a,
    fun a => Core.Guaranteed worlds (fun a w => ¬good a w) a))

theorem observation_eq_of_summary {W A : Type*} {full reduced : Set W}
    {good : A → W → Prop} (h : Core.SameSummary full reduced good) :
    observation full good = observation reduced good := by
  apply Prod.ext
  · exact propext h.1
  · apply Prod.ext
    · funext a
      exact propext (h.2 a).1
    · funext a
      exact propext (h.2 a).2

/-- Critical-world coverage, rather than an assumed trace equality, suffices to
preserve every finite execution of the same independent governance policy. -/
theorem retention_preserves_governed_trace {W A I C S E : Type*}
    (base : C → Set W) (evidence : C → I → W → Prop)
    (live : C → Set I) (good : C → A → W → Prop) (kept : Set I)
    (hits : ∀ c w, w ∈ base c →
      Core.Critical (Core.Worlds (base c) (evidence c) (live c)) (good c) w →
      ∃ i, i ∈ live c ∧ i ∈ kept ∧ ¬evidence c i w)
    (update : C → E → C)
    (policy : S → E → (Prop × ((A → Prop) × (A → Prop))) →
      (Prop × ((A → Prop) × (A → Prop))) → S)
    (events : List E) (context : C) (state : S) :
    Core.runPolicy
      (fun c => observation (Core.Worlds (base c) (evidence c) (live c)) (good c))
      update policy context state events =
    Core.runPolicy
      (fun c => observation (Core.Worlds (base c) (evidence c) (live c ∩ kept)) (good c))
      update policy context state events := by
  apply Core.lifecycle_eq_of_observation_eq
  intro c
  apply observation_eq_of_summary
  exact (Core.future_retention_iff_hits base evidence live good kept).mpr hits c

structure AuditParameters where
  c₁ : ℝ
  c₂ : ℝ
  M₁ : ℝ
  M₂ : ℝ
  net : ℝ
  gross : ℝ

structure LogisticsParameters where
  capacity : ℝ
  orderLimit : ℝ
  lowerStock : ℝ
  upperStock : ℝ
  inventory : ℝ
  order : ℝ
  baseDepletion : ℝ

/-- These inputs assert external readiness; the mathematics does not authenticate them. -/
structure EvidenceStatus where
  jointLive : Bool
  componentsLive : Bool
  independentGate : Bool
  scopeMatches : Bool

def Ready (status : EvidenceStatus) : Prop :=
  status.componentsLive = true ∧ status.independentGate = true ∧ status.scopeMatches = true

/-- A withdrawn joint certificate leaves the independently live component bounds. -/
def availableBudget (jointLive : Bool) : ℝ :=
  if jointLive then Beacon.residualBound else 2 * Beacon.residualBound

theorem available_budget_bounds (b : Bool) :
    Beacon.residualBound ≤ availableBudget b ∧ 0 ≤ availableBudget b := by
  cases b <;> norm_num [availableBudget, Beacon.residualBound]

def AuditCheck (p : AuditParameters) (status : EvidenceStatus) : Prop :=
  Audit.Check Beacon.residualBound Beacon.residualBound (availableBudget status.jointLive)
    p.c₁ p.c₂ p.M₁ p.M₂ p.net p.gross

def LogisticsCheck (p : LogisticsParameters) (status : EvidenceStatus) : Prop :=
  Logistics.OrderMenu p.capacity p.orderLimit p.lowerStock p.upperStock p.inventory p.order
    p.baseDepletion (p.baseDepletion + availableBudget status.jointLive)

def AuditPermit (p : AuditParameters) (status : EvidenceStatus) : Prop :=
  Ready status ∧ AuditCheck p status

def LogisticsModelValid (p : LogisticsParameters) (status : EvidenceStatus) : Prop :=
  Logistics.ModelValid p.capacity p.orderLimit p.lowerStock p.upperStock p.inventory
    p.baseDepletion (p.baseDepletion + availableBudget status.jointLive)

def LogisticsPermit (p : LogisticsParameters) (status : EvidenceStatus) : Prop :=
  Ready status ∧ LogisticsModelValid p status ∧ LogisticsCheck p status

/-- Sound transfer to actual finite trajectories, even when the declared envelope
is larger than the exact reachable set. No completeness claim about reachability. -/
theorem beacon_audit_safe (inputs : ℕ → Beacon.Input) (n : ℕ) (b : Bool)
    (p : AuditParameters) (status : EvidenceStatus) (h : AuditCheck p status) :
    Audit.PointSafe p.c₁ p.c₂ p.M₁ p.M₂ p.net p.gross
      (Beacon.residual₁ b (Beacon.trajectory inputs n))
      (Beacon.residual₂ b (Beacon.trajectory inputs n)) := by
  have hr := Beacon.trajectory_joint_residual inputs n b
  have hc := Beacon.component_bounds hr
  have hb := available_budget_bounds status.jointLive
  apply (Audit.robust_iff_check Beacon.bounds_positive.1.le Beacon.bounds_positive.1.le hb.2).mpr h
  exact ⟨hr.1, hc.1, hr.2.1, hc.2, hr.2.2.trans hb.1⟩

theorem beacon_logistics_safe (inputs : ℕ → Beacon.Input) (n : ℕ) (b : Bool)
    (p : LogisticsParameters) (status : EvidenceStatus) (h : LogisticsCheck p status) :
    Logistics.StepSafe p.capacity p.orderLimit p.lowerStock p.upperStock p.inventory p.order
      (p.baseDepletion + Beacon.residual₁ b (Beacon.trajectory inputs n) +
        Beacon.residual₂ b (Beacon.trajectory inputs n)) := by
  have hr := Beacon.trajectory_joint_residual inputs n b
  have he := Beacon.net_depletion_enclosure (d := p.baseDepletion) hr
  have hb := available_budget_bounds status.jointLive
  have hLH : p.baseDepletion ≤ p.baseDepletion + availableBudget status.jointLive := by linarith
  apply (Logistics.robustStep_iff_menu hLH).mpr h _ he.1
  linarith [he.2, hb.1]

/-- The connected contract consumes finite checkers, derives both original domain
specifications from an arbitrary recurrence history, and preserves an independently
pending scoped duty through an arbitrary finite trace without authorized closure. -/
theorem end_to_end_contract {Scope : Type*}
    (inputs : ℕ → Beacon.Input) (n : ℕ) (b : Bool)
    (audit : AuditParameters) (logistics : LogisticsParameters) (status : EvidenceStatus)
    (hready : Ready status) (ha : AuditCheck audit status) (hl : LogisticsCheck logistics status)
    (hphysical : LogisticsModelValid logistics status)
    (old : Core.ScopeKey Scope → Prop) (key : Core.ScopeKey Scope)
    (events : List (Core.ReviewEvent Scope)) (pending : old key)
    (noClose : ∀ event ∈ events, ¬Core.AuthorizedClose event key) :
    Audit.PointSafe audit.c₁ audit.c₂ audit.M₁ audit.M₂ audit.net audit.gross
      (Beacon.residual₁ b (Beacon.trajectory inputs n))
      (Beacon.residual₂ b (Beacon.trajectory inputs n)) ∧
    Logistics.StepSafe logistics.capacity logistics.orderLimit logistics.lowerStock
      logistics.upperStock logistics.inventory logistics.order
      (logistics.baseDepletion + Beacon.residual₁ b (Beacon.trajectory inputs n) +
        Beacon.residual₂ b (Beacon.trajectory inputs n)) ∧
    AuditPermit audit status ∧ LogisticsPermit logistics status ∧
    Core.runDuties old events key := by
  exact ⟨beacon_audit_safe inputs n b audit status ha,
    beacon_logistics_safe inputs n b logistics status hl,
    ⟨hready, ha⟩, ⟨hready, hphysical, hl⟩,
    Core.duty_persists_along_trace events old key pending noClose⟩

theorem missing_component_evidence_blocks_both (audit : AuditParameters)
    (logistics : LogisticsParameters) (status : EvidenceStatus)
    (missing : status.componentsLive = false) :
    ¬AuditPermit audit status ∧ ¬LogisticsPermit logistics status := by
  constructor <;> intro h <;> have hc := h.1.1 <;> simp [missing] at hc

/-! A connected, nontrivial withdrawal/recovery witness for both domains. -/

def exampleAudit : AuditParameters :=
  ⟨0, 0, Beacon.residualBound, Beacon.residualBound, Beacon.residualBound, Beacon.residualBound⟩

def exampleLogistics : LogisticsParameters := ⟨3, 1, 0, 1 / 2, 2, 1 / 3, 2⟩
def exampleStatus (live : Bool) : EvidenceStatus := ⟨live, true, true, true⟩

theorem joint_evidence_changes_both_decisions :
    AuditPermit exampleAudit (exampleStatus true) ∧
    LogisticsPermit exampleLogistics (exampleStatus true) ∧
    ¬AuditPermit exampleAudit (exampleStatus false) ∧
    ¬LogisticsPermit exampleLogistics (exampleStatus false) := by
  norm_num [AuditPermit, LogisticsPermit, Ready, AuditCheck, LogisticsCheck,
    LogisticsModelValid, Logistics.ModelValid,
    Audit.Check, Logistics.OrderMenu, exampleAudit, exampleLogistics, exampleStatus,
    availableBudget, Beacon.residualBound]

inductive Domain where
  | audit
  | logistics
  deriving DecidableEq

def examplePermit (live : Bool) (key : Core.ScopeKey Domain) : Prop :=
  key.generation = 0 ∧ match key.scope with
    | .audit => AuditPermit exampleAudit (exampleStatus live)
    | .logistics => LogisticsPermit exampleLogistics (exampleStatus live)

def exampleEvent (live : Bool) : Core.ReviewEvent Domain :=
  { relied := fun key => key.generation = 0
    permit := examplePermit live
    close := none }

/-- Evidence recovery restores permission in both models but leaves the review
opened by the preceding withdrawal. The two scopes remain distinct keys. -/
theorem withdrawal_recovery_keeps_reviews (domain : Domain) :
    let key : Core.ScopeKey Domain := ⟨domain, 0⟩
    examplePermit true key ∧
      Core.runDuties (fun _ => False) [exampleEvent false, exampleEvent true] key := by
  intro key
  have results := joint_evidence_changes_both_decisions
  have yes : examplePermit true key := by
    cases domain
    · exact ⟨rfl, results.1⟩
    · exact ⟨rfl, results.2.1⟩
  have no : ¬examplePermit false key := by
    cases domain
    · intro h
      exact results.2.2.1 h.2
    · intro h
      exact results.2.2.2 h.2
  refine ⟨yes, ?_⟩
  change Core.nextDuties (Core.nextDuties (fun _ => False) (exampleEvent false))
    (exampleEvent true) key
  apply Core.old_duty_persists
  · exact Core.lost_permit_opens_review rfl no
  · rintro ⟨request, hrequest, _, _⟩
    cases hrequest

end

end GrayZone

/-! Fail the build for project axioms or unexpected transitive logical assumptions.
Private names are mapped back to their user namespace; all safe generated project
declarations are included. This command is rerun explicitly in CI after the build. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut checked := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let normalizedName := name.eraseMacroScopes
    let publicName := (privateToUserName? normalizedName).getD normalizedName
    if (`GrayZone : Name).isPrefixOf publicName then
      match info with
      | .axiomInfo _ => throwError "Project axiom is forbidden: {name}"
      | _ => pure ()
      if !info.isUnsafe && !info.isPartial then
        checked := checked + 1
        if info.isTheorem then theorems := theorems + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Unexpected axiom {axiomName} used by {name}"
  if checked == 0 || theorems == 0 then
    throwError "No GrayZone proofs were audited"
  logInfo m!"AXIOM AUDIT PASSED: {theorems} theorems; {checked} safe project declarations."
