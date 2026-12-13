import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card

/-!
# Evidence, unresolved rules, and scoped duties

The semantic objects in this file are arbitrary types, not enumerated test grids.
A guarantee includes consistency: an empty reference set never authorizes an action.
`retention_iff_hits` characterizes preservation of consistency and both definite
verdicts. The separate duty state records reliance history; a recovered verdict
is not an authorized disposition of that history.
-/
namespace GrayZone.Core

universe u v z

section Guarantees
variable {W : Type u} {A : Type v}

/-- A non-vacuous guarantee over every world compatible with the live evidence.
A world may include both facts and an admissible rule interpretation. -/
def Guaranteed (worlds : Set W) (good : A → W → Prop) (a : A) : Prop :=
  worlds.Nonempty ∧ ∀ w ∈ worlds, good a w

/-- Every action a sound policy offers belongs to the semantic guaranteed menu. -/
theorem guaranteed_menu_maximal (worlds : Set W) (good : A → W → Prop)
    (offered : Set A)
    (consistent : offered.Nonempty → worlds.Nonempty)
    (sound : ∀ a ∈ offered, ∀ w ∈ worlds, good a w) :
    offered ⊆ {a | Guaranteed worlds good a} := by
  intro a ha
  exact ⟨consistent ⟨a, ha⟩, sound a ha⟩

/-- Refining a nonempty world set cannot remove an already guaranteed action. -/
theorem guaranteed_of_refinement {small large : Set W} {good : A → W → Prop}
    {a : A} (subset : small ⊆ large) (nonempty : small.Nonempty)
    (pass : Guaranteed large good a) : Guaranteed small good a := by
  exact ⟨nonempty, fun w hw => pass.2 w (subset hw)⟩

theorem empty_worlds_never_pass (good : A → W → Prop) (a : A) :
    ¬ Guaranteed (∅ : Set W) good a := by
  intro h
  rcases h.1 with ⟨w, hw⟩
  exact hw

/-- Consistency and both definite verdicts determine the four-way classification:
PASS, FAIL, HOLD, or INCONSISTENT. -/
def SameSummary (full reduced : Set W) (good : A → W → Prop) : Prop :=
  (full.Nonempty ↔ reduced.Nonempty) ∧
  ∀ a, (Guaranteed full good a ↔ Guaranteed reduced good a) ∧
    (Guaranteed full (fun a w => ¬good a w) a ↔
      Guaranteed reduced (fun a w => ¬good a w) a)

/-- A world which would destroy the reference consistency flag or a definite verdict. -/
def Critical (full : Set W) (good : A → W → Prop) (w : W) : Prop :=
  ¬full.Nonempty ∨ ∃ a,
    (Guaranteed full good a ∧ ¬good a w) ∨
    (Guaranteed full (fun a w => ¬good a w) a ∧ good a w)

/-- An enlarged reference set preserves every verdict exactly iff it admits no
critical world. This covers inconsistent reference contexts as well. -/
theorem sameSummary_iff_no_critical {full reduced : Set W}
    (good : A → W → Prop) (subset : full ⊆ reduced) :
    SameSummary full reduced good ↔
      ∀ w ∈ reduced, ¬Critical full good w := by
  classical
  constructor
  · intro h w hw hc
    rcases hc with hnone | ⟨a, hp | hn⟩
    · exact hnone (h.1.mpr ⟨w, hw⟩)
    · exact hp.2 (((h.2 a).1.mp hp.1).2 w hw)
    · exact (((h.2 a).2.mp hn.1).2 w hw) hn.2
  · intro h
    have consistent : full.Nonempty ↔ reduced.Nonempty := by
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, subset hw⟩
      · rintro ⟨w, hw⟩
        by_contra hn
        exact h w hw (Or.inl hn)
    refine ⟨consistent, ?_⟩
    intro a
    constructor
    · constructor
      · intro hp
        refine ⟨consistent.mp hp.1, ?_⟩
        intro w hw
        by_contra hn
        exact h w hw (Or.inr ⟨a, Or.inl ⟨hp, hn⟩⟩)
      · intro hp
        exact guaranteed_of_refinement subset (consistent.mpr hp.1) hp
    · constructor
      · intro hn
        refine ⟨consistent.mp hn.1, ?_⟩
        intro w hw hp
        exact h w hw (Or.inr ⟨a, Or.inr ⟨hn, hp⟩⟩)
      · intro hn
        exact guaranteed_of_refinement subset (consistent.mpr hn.1) hn
end Guarantees

section Evidence
variable {W : Type u} {A : Type v} {I : Type z}

/-- Only live evidence IDs are interpreted; the ID/validity registry is an input. -/
def Worlds (base : Set W) (evidence : I → W → Prop) (live : Set I) : Set W :=
  {w | w ∈ base ∧ ∀ i ∈ live, evidence i w}

theorem full_worlds_subset_retained (base : Set W) (evidence : I → W → Prop)
    (live kept : Set I) :
    Worlds base evidence live ⊆ Worlds base evidence (live ∩ kept) := by
  intro w hw
  exact ⟨hw.1, fun i hi => hw.2 i hi.1⟩

/-- Necessary and sufficient evidence retention: each critical world must be
excluded by at least one retained, still-live evidence ID. Neither the ID
registry nor authority/record-retention obligations are optimized away. -/
theorem retention_iff_hits (base : Set W) (evidence : I → W → Prop)
    (live kept : Set I) (good : A → W → Prop) :
    SameSummary (Worlds base evidence live)
      (Worlds base evidence (live ∩ kept)) good ↔
    ∀ w ∈ base, Critical (Worlds base evidence live) good w →
      ∃ i, i ∈ live ∧ i ∈ kept ∧ ¬evidence i w := by
  classical
  rw [sameSummary_iff_no_critical good
    (full_worlds_subset_retained base evidence live kept)]
  constructor
  · intro h w hw hc
    by_contra hn
    have hworld : w ∈ Worlds base evidence (live ∩ kept) := by
      refine ⟨hw, ?_⟩
      intro i hi
      by_contra he
      exact hn ⟨i, hi.1, hi.2, he⟩
    exact h w hworld hc
  · intro h w hw hc
    rcases h w hw.1 hc with ⟨i, hil, hik, he⟩
    exact he (hw.2 i ⟨hil, hik⟩)

/-- A family can contain withdrawals, rule revisions and changed action sets
(encoded by the context's predicate). Preservation is required in every allowed
context, not only in the present one. -/
theorem future_retention_iff_hits {C : Type*}
    (base : C → Set W) (evidence : C → I → W → Prop)
    (live : C → Set I) (good : C → A → W → Prop) (kept : Set I) :
    (∀ c, SameSummary (Worlds (base c) (evidence c) (live c))
      (Worlds (base c) (evidence c) (live c ∩ kept)) (good c)) ↔
    (∀ c w, w ∈ base c → Critical (Worlds (base c) (evidence c) (live c))
      (good c) w → ∃ i, i ∈ live c ∧ i ∈ kept ∧ ¬evidence c i w) := by
  constructor
  · intro h c
    exact (retention_iff_hits (base c) (evidence c) (live c) kept (good c)).mp (h c)
  · intro h c
    exact (retention_iff_hits (base c) (evidence c) (live c) kept (good c)).mpr (h c)
end Evidence

section AllWithdrawals
variable {I R O : Type*} [DecidableEq I]

/-- An ID is essential if deleting it changes an output in at least one allowed
rule/withdrawal context. Output may include consistency, verdicts and other
explicitly required information. -/
def Essential (catalog : Finset I) (output : R → Finset I → O) : Set I :=
  {i | i ∈ catalog ∧ ∃ rule live, live ⊆ catalog ∧ i ∈ live ∧
    output rule live ≠ output rule (live.erase i)}

def PreservesAllWithdrawals (catalog : Finset I) (output : R → Finset I → O)
    (kept : Finset I) : Prop :=
  ∀ rule live, live ⊆ catalog → output rule live = output rule (live ∩ kept)

private theorem erased_inter_eq {live kept : Finset I} {i : I} (notKept : i ∉ kept) :
    live.erase i ∩ kept = live ∩ kept := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · intro h
    exact ⟨h.1.2, h.2⟩
  · intro h
    refine ⟨⟨?_, h.1⟩, h.2⟩
    intro heq
    exact notKept (heq ▸ h.2)

/-- Under all independent withdrawals, retaining every essential ID is both
necessary and sufficient. The converse uses induction, not a bounded test grid. -/
theorem all_withdrawals_iff_essential (catalog : Finset I)
    (output : R → Finset I → O) (kept : Finset I) :
    PreservesAllWithdrawals catalog output kept ↔
      ∀ i ∈ Essential catalog output, i ∈ kept := by
  classical
  constructor
  · intro preserved i hi
    rcases hi with ⟨hic, rule, live, hsub, hil, changed⟩
    by_contra notKept
    apply changed
    calc
      output rule live = output rule (live ∩ kept) := preserved rule live hsub
      _ = output rule (live.erase i ∩ kept) :=
        congrArg (output rule) (erased_inter_eq notKept).symm
      _ = output rule (live.erase i) :=
        (preserved rule (live.erase i) (Finset.Subset.trans (Finset.erase_subset i live) hsub)).symm
  · intro allKept rule live
    refine Finset.strongInductionOn live ?_
    intro live ih hsub
    by_cases alreadyKept : live ⊆ kept
    · rw [Finset.inter_eq_left.mpr alreadyKept]
    · obtain ⟨i, hil, notKept⟩ := Finset.not_subset.mp alreadyKept
      have unchanged : output rule live = output rule (live.erase i) := by
        by_contra changed
        exact notKept (allKept i ⟨hsub hil, rule, live, hsub, hil, changed⟩)
      calc
        output rule live = output rule (live.erase i) := unchanged
        _ = output rule (live.erase i ∩ kept) :=
          ih (live.erase i) (Finset.erase_ssubset hil)
            (Finset.Subset.trans (Finset.erase_subset i live) hsub)
        _ = output rule (live ∩ kept) :=
          congrArg (output rule) (erased_inter_eq notKept)

/-- A concrete unique least retained catalog exists because the candidate
catalog is finite. This is inclusion minimality, not a runtime complexity claim. -/
noncomputable def essentialCatalog (catalog : Finset I)
    (output : R → Finset I → O) : Finset I := by
  classical
  exact catalog.filter (fun i => i ∈ Essential catalog output)

theorem essential_catalog_least (catalog : Finset I) (output : R → Finset I → O) :
    PreservesAllWithdrawals catalog output (essentialCatalog catalog output) ∧
    ∀ kept, PreservesAllWithdrawals catalog output kept →
      essentialCatalog catalog output ⊆ kept := by
  classical
  have members : ∀ i, i ∈ essentialCatalog catalog output ↔ i ∈ Essential catalog output := by
    intro i
    simp only [essentialCatalog, Finset.mem_filter]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨h.1, h⟩
  constructor
  · apply (all_withdrawals_iff_essential catalog output _).mpr
    intro i hi
    exact (members i).mpr hi
  · intro kept preserved i hi
    exact (all_withdrawals_iff_essential catalog output kept).mp preserved i ((members i).mp hi)
/-- Two equal-content IDs can substitute for each other today but not under
independent expiry. This is a counterexample, not a timing benchmark. -/
theorem current_retention_is_not_future_retention :
    let catalog : Finset Bool := {false, true}
    let kept : Finset Bool := {false}
    let output : Unit → Finset Bool → Bool := fun _ live => decide live.Nonempty
    output () catalog = output () (catalog ∩ kept) ∧
      ¬PreservesAllWithdrawals catalog output kept := by
  dsimp
  constructor
  · decide
  · intro h
    have impossible := h () {true} (by decide)
    change true = false at impossible
    cases impossible

end AllWithdrawals

section Observation
variable {W : Type u} {F : Type v}

/-- A binary decoder is correct only on compatible worlds; absent reports impose
no obligation to invent a world. -/
def HasExactDecoder (worlds : Set W) (observe : W → F) (property : W → Prop) : Prop :=
  ∃ decoder : F → Bool,
    ∀ w ∈ worlds, (decoder (observe w) = true ↔ property w)

def FiberConstant (worlds : Set W) (observe : W → F) (property : W → Prop) : Prop :=
  ∀ w ∈ worlds, ∀ v ∈ worlds, observe w = observe v → (property w ↔ property v)

/-- Exact information sufficiency, with both necessity and a constructed decoder. -/
theorem exact_decoder_iff_fiber_constant (worlds : Set W)
    (observe : W → F) (property : W → Prop) :
    HasExactDecoder worlds observe property ↔ FiberConstant worlds observe property := by
  classical
  constructor
  · rintro ⟨decoder, correct⟩ w hw v hv heq
    rw [←correct w hw, ←correct v hv, heq]
  · intro h
    refine ⟨fun f => decide (∃ w ∈ worlds, observe w = f ∧ property w), ?_⟩
    intro w hw
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, heq, hp⟩
      exact (h v hv w hw heq).mp hp
    · intro hp
      exact ⟨w, hw, rfl, hp⟩

/-- Even complete facts cannot select a sound binary answer when two allowed
rule interpretations disagree at the same fact. Coarser fact reports cannot
repair that disagreement either. -/
theorem rule_disagreement_blocks_fact_decoder {Fact Rule Report : Type*}
    (worlds : Set (Fact × Rule)) (factReport : Fact → Report)
    (property : Fact × Rule → Prop) (fact : Fact) (r₁ r₂ : Rule)
    (h₁ : (fact, r₁) ∈ worlds) (h₂ : (fact, r₂) ∈ worlds)
    (yes : property (fact, r₁)) (no : ¬property (fact, r₂)) :
    ¬HasExactDecoder worlds (fun w => factReport w.1) property := by
  intro decoder
  have h := (exact_decoder_iff_fiber_constant worlds
    (fun w => factReport w.1) property).mp decoder
  exact no ((h (fact, r₁) h₁ (fact, r₂) h₂ rfl).mp yes)
end Observation

section Duties

/-- A new episode has a new generation even if its operational scope is reused. -/
structure ScopeKey (Scope : Type u) where
  scope : Scope
  generation : Nat
  deriving DecidableEq

/-- Authorization is an external policy fact about this exact request.
Cryptographic identity and legal authority are outside this abstract model. -/
structure CloseRequest (Scope : Type u) where
  target : ScopeKey Scope
  authorized : Prop

structure ReviewEvent (Scope : Type u) where
  relied : ScopeKey Scope → Prop
  permit : ScopeKey Scope → Prop
  close : Option (CloseRequest Scope)

variable {Scope : Type u}

def AuthorizedClose (event : ReviewEvent Scope) (key : ScopeKey Scope) : Prop :=
  ∃ request, event.close = some request ∧ request.target = key ∧ request.authorized

/-- New review obligations take priority over a simultaneous closure request. -/
def nextDuties (old : ScopeKey Scope → Prop) (event : ReviewEvent Scope)
    (key : ScopeKey Scope) : Prop :=
  (event.relied key ∧ ¬event.permit key) ∨
    (old key ∧ ¬AuthorizedClose event key)

theorem lost_permit_opens_review {old : ScopeKey Scope → Prop}
    {event : ReviewEvent Scope} {key : ScopeKey Scope}
    (relied : event.relied key) (lost : ¬event.permit key) :
    nextDuties old event key := Or.inl ⟨relied, lost⟩

/-- This conclusion holds independently of the new numeric/permission verdict. -/
theorem old_duty_persists {old : ScopeKey Scope → Prop}
    {event : ReviewEvent Scope} {key : ScopeKey Scope}
    (pending : old key) (noClose : ¬AuthorizedClose event key) :
    nextDuties old event key := Or.inr ⟨pending, noClose⟩

theorem recovered_permit_does_not_close {old : ScopeKey Scope → Prop}
    {event : ReviewEvent Scope} {key : ScopeKey Scope}
    (recovered : event.permit key) (pending : old key)
    (noClose : ¬AuthorizedClose event key) :
    nextDuties old event key ∧ event.permit key :=
  ⟨old_duty_persists pending noClose, recovered⟩

theorem different_target_cannot_close {event : ReviewEvent Scope}
    {request : CloseRequest Scope} {key : ScopeKey Scope}
    (issued : event.close = some request) (different : request.target ≠ key) :
    ¬AuthorizedClose event key := by
  rintro ⟨other, hother, htarget, hauth⟩
  have heq : request = other := Option.some.inj (issued.symm.trans hother)
  exact different ((congrArg CloseRequest.target heq).trans htarget)

theorem different_scope_cannot_close {event : ReviewEvent Scope}
    {request : CloseRequest Scope} {key : ScopeKey Scope}
    (issued : event.close = some request)
    (different : request.target.scope ≠ key.scope) :
    ¬AuthorizedClose event key := by
  apply different_target_cannot_close issued
  intro h
  exact different (congrArg ScopeKey.scope h)

theorem different_generation_cannot_close {event : ReviewEvent Scope}
    {request : CloseRequest Scope} {key : ScopeKey Scope}
    (issued : event.close = some request)
    (different : request.target.generation ≠ key.generation) :
    ¬AuthorizedClose event key := by
  apply different_target_cannot_close issued
  intro h
  exact different (congrArg ScopeKey.generation h)

def runDuties (old : ScopeKey Scope → Prop) :
    List (ReviewEvent Scope) → (ScopeKey Scope → Prop)
  | [] => old
  | event :: rest => runDuties (nextDuties old event) rest

/-- Arbitrary finite traces preserve a pending episode unless an authorized
closure of that exact scope and generation occurs somewhere in the trace. -/
theorem duty_persists_along_trace (events : List (ReviewEvent Scope))
    (old : ScopeKey Scope → Prop) (key : ScopeKey Scope)
    (pending : old key)
    (noClose : ∀ event ∈ events, ¬AuthorizedClose event key) :
    runDuties old events key := by
  induction events generalizing old with
  | nil => exact pending
  | cons event rest ih =>
    apply ih (nextDuties old event)
    · exact old_duty_persists pending (noClose event (by simp))
    · intro later hlater
      exact noClose later (by simp [hlater])
end Duties

section Lifecycle
variable {C S E V : Type*}

/-- Context updates and the independent policy/authority state are common to
both executions. The policy reads both the old and the new observation. -/
def runPolicy (observe : C → V) (update : C → E → C)
    (policy : S → E → V → V → S) (context : C) (state : S) : List E → C × S
  | [] => (context, state)
  | event :: rest =>
    let next := update context event
    runPolicy observe update policy next
      (policy state event (observe context) (observe next)) rest

/-- Preserving every allowed context's output preserves arbitrary finite
executions of a common responsibility policy. This does not delete the policy
state, change authority inputs, or identify separate evidence IDs. -/
theorem lifecycle_eq_of_observation_eq (left right : C → V)
    (update : C → E → C) (policy : S → E → V → V → S)
    (same : ∀ c, left c = right c) (events : List E) (context : C) (state : S) :
    runPolicy left update policy context state events =
      runPolicy right update policy context state events := by
  induction events generalizing context state with
  | nil => rfl
  | cons event rest ih =>
    simp only [runPolicy, same]
    exact ih _ _
end Lifecycle

end GrayZone.Core
