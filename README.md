# Beacon × Finite Closure — Gray-Zone Assurance

[![Lean verification](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance/actions/workflows/verify.yml)

**何が分からなくても判断できるかを、証明できる形にする。**

監査や需要予測に基づく物流判断では、不確実性をすべて解消する前に意思決定が必要になる。本研究は、指定した保証を満たす**全選択肢**、そのために必要な**証拠・観測の精度**、証拠の失効後も残る**確認義務**を、共通の数理から導く。

**Preserve justified choices while leaving harmless uncertainty unresolved.** This Lean formalization connects evidence sufficiency, exact robust decision boundaries, a joint residual derived from the published Beacon recurrence, scoped responsibility continuity, and the conditions for reusable assurance certificates.

**企業活動との接続：** [CoffeeBench Assurance](https://github.com/GhostDriftTheory/coffeebench-assurance) では、正当な取引を妨げずに不適切な取引を抑えること、判断できる範囲を見極めること、未履行の責任を残すことを模擬経済環境で検証した。本研究は、これらに共通する保証原理を数学的に明らかにする。[数理と実行検証の対応](#connection-to-coffeebench-assurance-and-assurance-economics)

| 場面 | 数理的に明らかにすること | 具体的な結果 |
|---|---|---|
| 監査の定量診断 | 個別・正味・非相殺の条件を同時に満たす候補と、必要な共同証拠の精度 | 例では共同上限 `B ≤ 6` が必要十分。個々の未知額を正確に同定する必要はない |
| 需要予測下の物流 | 保証可能な発注範囲、必要な予測精度、将来も実行可能な選択肢 | 例では予測誤差 `20` 以下で十分。任意有限期間の後退計算と非先見的方策の存在が同値 |
| 証拠の保持と失効 | どの情報を省けるか、どの情報は将来の再判定に必要か | 将来文脈の判定保存を必要十分条件で特徴づけ、全独立失効を許す有限台帳では一意の最小保持集合を証明 |
| 保証資産の移植・持続性 | 保証境界の精密化、証明書の意味保存移植、変更後の再検査 | 元のBeacon全履歴監査の厳密二点判定、双対証明書の再利用条件、責任継続を形式検証 |
| 判断後の責任 | 保証回復と既存義務の終了を区別する | 同じスコープ・世代に対する権限付き終了がなければ、既存義務は任意有限履歴を通じて残る |

**検証状況：** Lean **4.19.0** によるローカルビルド・警告をエラーとした再検査・推移的公理監査が成功。GitHub Actions用の設定を同梱している。リモートCIの成功は、公開先で実行された結果によって確認する。

## 1. What is proved

The results concern **declared mathematical models**. They do not require a point forecast to be exact or every evidence-compatible unknown value to be identified. Instead, they determine which remaining uncertainty changes the specified guarantee.

The public proof map is deliberately small:

| Source | Main results |
|---|---|
| [GrayZone/Core.lean](GrayZone/Core.lean) | Non-vacuous guarantees; `retention_iff_hits`; `all_withdrawals_iff_essential`; exact observation decoders; scoped duties and finite traces |
| [GrayZone/Audit.lean](GrayZone/Audit.lean) | `robust_iff_check`; `robust_iff_zero_and_budget`; `largest_budget`; executable `checkAudit` and its correctness theorem; `Support.exact_support`, `Support.affine_robust_iff`, `Support.rhs_update_of_margin`, capped-budget certificates |
| [GrayZone/Logistics.lean](GrayZone/Logistics.lean) | `robustStep_iff_menu`; `forecast_tolerance_iff`; `reportRobust_iff`; `finite_horizon_iff`; `first_order_extends_iff`; executable `checkOrder` and its correctness theorem; `backward_append`, `backward_prefix_reuse` |
| [GrayZone/Beacon.lean](GrayZone/Beacon.lean) | `trajectory_invariant`; `trajectory_joint_residual`; component and net-depletion enclosures; `Parametric.trajectory_support`, `Parametric.maximal_closed_form`, `Parametric.support_is_sharp` and published trajectory equivalence |
| [GrayZone.lean](GrayZone.lean) | Non-vacuous domain bridges; `end_to_end_contract`; `retention_preserves_governed_trace`; actual withdrawal/recovery examples; `Sharp.published_audit_iff`, `Sharp.strict_gain_over_optimal_component_rectangle`, `reused_certificate_keeps_responsibility`; automatic transitive axiom audit |

The original universal specifications and their finite inequality counterparts are defined separately, then proved equivalent. Finite examples illustrate the theorems; they are not substituted for the general proofs.

### Auditing: derive the required evidence budget

Let the nonnegative uncertain effects satisfy

\[
W(B)=\{(x,y):0\le x\le U,\;0\le y\le V,\;x+y\le B\}.
\]

For a candidate \((c_1,c_2)\), the original specification requires, for **every real-valued** point in this set,

\[
|x-c_1|\le M_1,\quad |y-c_2|\le M_2,\quad
|x+y-c_1-c_2|\le N,\quad |x-c_1|+|y-c_2|\le G.
\]

`robust_iff_check` proves the exact finite counterpart using attained extrema. `robust_iff_zero_and_budget` derives a largest acceptable joint budget \(B^*\): for \(0\le B\le U+V\), the specification holds iff the zero-budget case holds and \(B\le B^*\). `largest_budget` also proves that \(B^*\) itself is admissible when the zero-budget case passes.

With \(U=V=6\), zero candidate adjustments and all four limits equal to \(6\), validity is exactly **\(B\le6\)**. Dropping the joint constraint admits \((6,6)\), which violates the specification. Conversely, `joint_certificate_unnecessary` proves that when the independent rectangle already passes, this particular quantitative decision does not require an additional joint certificate.

The code also proves that net cancellation can conceal unacceptable individual and gross deviations, and that the zero-budget guard cannot be removed. The diagnostic is a conservative abstract model, **not an encoding of audit standards or an audit opinion**.

### Logistics: derive required forecast accuracy and preserve future choices

Inventory is \(i\), the order is \(q\), and net depletion \(w\) lies in a nonempty interval \([L,H]\). The order must be selected **before** current depletion is known. Requiring order and capacity limits and next inventory in \([A,Z]\) is exactly equivalent to

\[
\max(0,A+H-i)\le q\le\min(Q,C-i,Z+L-i).
\]

For a symmetric forecast error \(e\in[0,p]\) and separate loss bound \(R\ge0\), the depletion envelope is \([p-e,p+e+R]\). For a physically admissible fixed order, the required error tolerance is

\[
e\le e^*=\min\{p,\;i+q-A-p-R,\;Z+p-i-q\}.
\]

For \(i=80,q=50,p=105,R=5,A=0,Z=45,C=160,Q=80\), **\(e^*=20\)**. Precision beyond that threshold is unnecessary for this stated guarantee, though it may matter to cost, ranking or other purposes. A point-forecast order of \(20\) is separately proved insufficient for the declared demand/loss envelope.

`finite_horizon_iff` proves, for **any finite list of periods**, that the computed backward interval contains the current inventory iff a safe nonanticipative policy exists. It includes zero periods and empty viable sets. `feedback_safe` constructs a safe feedback policy; `first_order_extends_iff` characterizes **every** first order that admits a safe continuation. The policy type chooses an order before it receives the current depletion, preventing future demand from being used in that order.

The partial-observation theorem uses one common order for every inventory compatible with the report. A formal example shows why “each actual inventory has some acceptable order” does not imply “one order works for the observed report.” Additional examples distinguish adaptive orders from initially fixed orders and present safety from future viability.

### Evidence: preserve the distinctions that matter

`Core.Guaranteed` contains an explicit nonemptiness requirement. Contradictory evidence cannot certify every action through an empty universal quantifier.

`retention_iff_hits` characterizes exact preservation of consistency and both definite verdicts, hence the full PASS/FAIL/HOLD/INCONSISTENT distinction. Every world that would change a definite verdict or consistency must be excluded by at least one retained, currently valid evidence item. The future-context theorem applies the same condition to all declared withdrawals and rule revisions.

If **every independent withdrawal subset** of a finite catalog is admitted, `all_withdrawals_iff_essential` proves that preserving every output is equivalent to retaining every essential ID. `essential_catalog_least` constructs the unique least retained catalog. This is inclusion minimality under the specified context family, not an efficient algorithm or a measured storage saving.

`exact_decoder_iff_fiber_constant` proves precisely when factual observations suffice to determine an exact binary verdict. If two admissible rule interpretations disagree on the same fully known facts, further factual precision alone cannot resolve that disagreement. Abstention, rule clarification and an authorized decision remain possible; the theorem does not prohibit them.

### Beacon and responsibility: a concrete connected proof

The recurrence uses the two published matrices and inputs \(k\in\{0,1,2\}\):

\[
T_j=\frac1{9600}
\begin{pmatrix}1200+j&-1\\-1&1200+j\end{pmatrix},
\quad j\in\{0,1\},\qquad z'=T_jz+ke_0.
\]

Starting from zero, Lean proves for arbitrary finite histories that

\[
z_0\ge0,\quad z_1\le0,\quad z_0-z_1\le\frac{9600}{4199},
\]

and therefore the two nonnegative residuals have the **joint** bound

\[
r_1+r_2\le R_0=\frac{1202}{4199}.
\]

`beacon_audit_safe` and `beacon_logistics_safe` transfer this derived enclosure into the original domain specifications. `end_to_end_contract` combines those transfers, independent evidence/approval/scope gates, physical validity of logistics inputs, and preservation of an already pending scoped duty along any finite trace without authorized closure.

`withdrawal_recovery_keeps_reviews` supplies an additional connected example: the same joint certificate supports both domain decisions; withdrawal to independently valid component bounds removes permission; restoration recovers permission but leaves both scoped reviews open. `retention_preserves_governed_trace` separately derives lifecycle equality from the critical-world evidence criterion under a common update and governance policy.

The original numerical triangle is an **outer bound**, not an exact characterization of reachable states. The original transfer lemmas are sufficient guarantees relative to that envelope. The new endpoint equivalence below is exact for the stated audit and net-depletion specifications across the declared recurrence histories, not for arbitrary predicates or arbitrary systems. Interpreting the residuals as monetary effects or demand requires an independently justified model and scaling.

#### Sharper assurance and reuse

The extension proves the **supremal** residual bounds for the normalized symmetric positive family
\(u'=k+a u+bv,\ v'=bu+av\), with \(0\le b\le a\le A\), \(A+b<1\), and \(0\le k\le K\).
The maximal admissible history converges to the fixed point obtained from

\[
S=\frac{K}{1-A-b},\quad D=\frac{K}{1-A+b},\qquad
U=\frac{S+D}{2},\quad V=\frac{S-D}{2}.
\]

The parameterized inductive proof and convergence theorem apply to arbitrary finite histories, not just tested horizons. With the published coefficients, the four projections of the residual pair have minimum zero and sharp upper bounds:

| Projection | Supremum |
|---|---:|
| First residual | `8406/29393` |
| Second residual | `8/29393` |
| Sum | `1202/4199` |
| Difference | `2/7` |

The actual maximal discrete published history is a witness approaching these bounds. `Sharp.published_audit_iff` proves that the **original closed audit diagnostic** holds on every finite published history iff it holds at \((0,0)\) and \((8406/29393,8/29393)\). The upper endpoint need not be reached at finite time. `Sharp.strict_gain_over_optimal_component_rectangle` supplies a concrete decision certified by the sharp test but rejected even by an optimal separate-component rectangle. This is a comparison of information representations, not a claim of advantage over a solver using the same exact joint supports. `Sharp.logistics_all_histories_iff` gives the analogous net-depletion endpoint equivalence for the parameter family. Neither result authenticates an input model.

For finite linear constraints, `Support.ExactCertificate` states the independently checkable conditions on a primal attaining witness and nonnegative dual row weights against the original constraints. `certificate_guaranteed_iff` derives an exact non-vacuous threshold test, `transported_certificate_guaranteed_iff` reuses it through an affine image with an explicit objective correspondence, and `reused_certificate_keeps_responsibility` connects the fixed-dual margin test after a right-hand-side change to current evidence/authority/scope gates and persistence of a prior duty. A changed domain must actually satisfy the mapping and freshness premises. The margin test is sufficient, not necessary for all possible new certificates. The capped-budget certificate conditions in `Support.capped_robust_iff` verify an explicit witness; they do not claim a Lean-verified general greedy generator.

The logistics suffix/prefix reuse theorem proves equality of the backward viability result when the recomputed suffix agrees under the unchanged prefix; it does not claim constant-time change detection or a measured maintenance saving. All of these mechanisms are available in principle to an equally capable alternative architecture. Empirical construction and repair costs, including failed reuse attempts, are addressed separately in [Assurance Economics](https://github.com/GhostDriftTheory/beacon-finite-closure-economics). No real AWS product comparison or human labor study is established by these proofs.

### A machine-checked bridge from CoffeeBench's permission to four-way assurance

A separate [CoffeeBench × Gray-Zone bridge](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/668b62a42add470ae84f5495f2199ed4a5a3be2b/REPORT.md#cross-domain-four-way-assurance-bridge) connects the original CoffeeBench integer-threshold model to the `Guaranteed` and `SameSummary` predicates in this repository. It distinguishes PASS, FAIL, HOLD and INCONSISTENT, yet exactly preserves the old binary permission when model availability and independent authority are unchanged. Reusing the original upper-certificate theorem on sign-reversed loads recovers the lower-bound distinction. Four sealed CoffeeBench replay records and the original 3 kg residual obligation provide concrete checks; the [Lean proof and separate verification receipt](https://github.com/GhostDriftTheory/coffeebench-assurance/tree/668b62a42add470ae84f5495f2199ed4a5a3be2b/formal/gray_zone) establish the connection for the stated exact projection and bucket-product conditions, not for arbitrary auditing models or the historical Python implementation.

## 2. Executable checkers and their limits

`Audit.checkAudit` and `Logistics.checkOrder` operate on exact rational numbers and return a `Bool`. Each has a theorem proving:

> The checker returns `true` iff its model-validity conditions hold and the **original real-valued universal specification** holds after casting the rational inputs.

Thus the checker is verified against all real-valued scenarios in its envelope, not just a finite rational grid. Invalid inputs, including empty demand intervals, are rejected. Both accepted and rejected concrete computations are kernel-checked with `decide +kernel`.

A `false` result means that the stated robust guarantee is unavailable or the model inputs are invalid. It is not proof that the actual world violates the constraints, nor is this Boolean API a replacement for the core four-way evidence semantics.

The executable refinement covers these **single-decision checkers**. The general real-valued finite-horizon policy construction and classical observation-decoder existence theorem are mathematical results; this release does not claim an extracted, verified production planner, parser, database or service.

## 3. Reproduce the proofs

Install [Lean through elan](https://github.com/leanprover/elan), then run from the directory containing the Lake configuration:

```sh
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Data.Set.Basic Mathlib.Data.Finset.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Analysis.SpecificLimits.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset
lake --wfail build
lake env lean -DwarningAsError=true GrayZone.lean
```

The toolchain is pinned to **Lean 4.19.0**. Mathlib is pinned to commit **`c44e0c8ee63ca166450922a373c7409c5d26b00b`** (v4.19.0); all transitive revisions are recorded in the manifest. The cache accelerates dependency preparation; it does not replace checking this project's proof terms.

The delivered sources passed both verification commands locally. The final entry-point run reports:

```text
AXIOM AUDIT PASSED: 304 theorems; 578 safe project declarations.
```

These counts include generated declarations and are verification metadata, not a measure of research novelty. The audit checks all safe `GrayZone` declarations, including private declarations, and rejects project axiom declarations and transitive logical assumptions outside **`propext`, `Classical.choice`, `Quot.sound`**. The source contains no proof placeholders, new logical axioms or native-evaluation proof shortcuts. Ordinary compiler-generated unsafe runtime helpers are not mathematical proof dependencies and are excluded from the safe-declaration audit.

The single CI workflow uses pinned action revisions, installs the pinned toolchain, fetches the required dependency cache, builds the proofs and explicitly reruns the entry point and audit. It runs on pushes, pull requests and manual dispatch. No Z3 installation, Python verification script or external foundation repository is required for this Lean package.

### Eleven tracked files

Five Lean source files contain all definitions, general proofs, examples, checker refinements and the audit. The other six are this README, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.gitignore`, and `.github/workflows/verify.yml`. Build caches and dependencies are excluded.

Upload the **contents of the extracted project directory** to the repository root, preserving both `GrayZone/` and `.github/workflows/`. Uploading the ZIP itself does not install a runnable Lean project. GitHub Pages, a separate report, and duplicated result logs are unnecessary for this release.

## 4. Boundaries and relation to existing research

| Established here | Independently required or outside this release |
|---|---|
| Exact robust choices and required numerical precision in the declared models | Real-world model validity, forecast calibration, evidence authenticity and completeness of applicable requirements |
| A conservative quantitative audit diagnostic | Audit standards as a whole, qualitative materiality, fraud assessment, professional judgment or audit opinions |
| Exact finite-horizon viability with observed inventory | Time-correlated or partially observed multi-period uncertainty, lead times, multiple items/warehouses, discrete lots or backlogs |
| Future-context preservation and an inclusion-minimal catalog under all withdrawals | Minimum cost over arbitrary alternative evidence methods, minimum retention under a different context family, or efficient computation |
| Scope/generation-specific duty persistence | Fresh generation allocation, registry implementation, cryptographic identities, legal authority or actual execution of duties |
| Rational checker correctness and a connected mathematical contract | End-to-end correctness of an external application, a general time-varying evidence/authority system, or independent third-party certification |

The finite-horizon model uses a fully observed inventory, per-period rectangular uncertainty, immediate replenishment, one item and continuous quantities. The one-step algebraic theorems are more general; the executable checker and governed logistics permit additionally require explicit physical validity.

The public numerical origin is the [assurance economics research at a fixed revision](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/c769ef6d447b037875146431ef7488f3bc0d6ed1). The [finite-closure foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations) and [Responsibility OS foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations) provide the broader research context. They are references, not imported Lake dependencies; this package proves its declared construction independently.

Robust counterparts, adjustable robust decisions, sufficient observations and inductive invariants have established mathematical precedents. This contribution is their explicit connection to the declared numerical assurance and responsibility models, including proof-obligation boundaries and executable refinements. It is **not** a proof of exclusivity, priority, irreducibility to existing methods, or superiority over a strong comparator.

**経済性研究との接続：** 本成果は「どの精度・証拠・再確認を、保証と正当な選択肢を保ったまま省けるか」の数理的根拠を与える。総費用が下がるかは、証拠取得・証明作成・保守・失効・再検証・人間の判断・義務履行の費用を含めて別途評価する。このLean成果から実測の費用削減率は導かれない。

### Connection to CoffeeBench Assurance and assurance economics

**Assurance should protect legitimate economic activity, not merely restrict activity.** The separate [CoffeeBench Assurance study](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/0e9a4d605bfb3ceaff31fabb581c8ad34a305c5a/REPORT.md#supplementary-executable-evidence) makes this problem concrete through scripted native business operations, evidence-based controls and responsibility replays. The following is a retrospective correspondence between its recorded observations and the mathematical principles formalized here.

| Recorded CoffeeBench observation | Related Gray-Zone theorem | Common assurance question |
|---|---|---|
| Under the added evidence contract, both assurance adapters blocked an inflated reciprocal trade at $150/kg and permitted a legitimate reciprocal trade at $20/kg, despite a shared roundtrip pattern. | [`guaranteed_menu_maximal`](GrayZone/Core.lean#L26) | How can all actions satisfying the declared guarantee remain available, rather than rejecting an entire class by pattern alone? |
| Identical visible evidence with different hidden intent was indistinguishable to both methods. | [`exact_decoder_iff_fiber_constant`](GrayZone/Core.lean#L274) | When can a target judgment be determined from observations, and when must uncertainty remain explicit? |
| A current-rows-only recipient made one incorrect future judgment; both the provenance-preserving conventional method and the D method answered all four correctly. | [`future_retention_iff_hits`](GrayZone/Core.lean#L142), [`retention_preserves_governed_trace`](GrayZone.lean#L66) | Which distinctions must survive evidence withdrawal and rule changes to preserve the required future judgments? |
| A 10 kg order, 7 kg delivery and $56 payment left a 3 kg delivery obligation under the modeled shipment contract. | [`recovered_permit_does_not_close`](GrayZone/Core.lean#L347), [`duty_persists_along_trace`](GrayZone/Core.lean#L387) | How can recovered permission or review be kept distinct from authorized closure of an outstanding duty? |

The trade study covers 11 scenarios and 33 scripted native sessions; both C and D matched all 11 expectations. These observations illustrate the shared assurance problems, not a direct experimental validation of the later Gray-Zone theorems. The new proofs were not supplied to the CoffeeBench workers or executed as part of those experiments. That retrospective correspondence is not a machine-checked refinement between the two implementations, a result on autonomous benchmark scores, or evidence of exclusive capability. The separate, later [four-way semantic bridge](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/668b62a42add470ae84f5495f2199ed4a5a3be2b/REPORT.md#cross-domain-four-way-assurance-bridge) proves a model-level connection under explicit integer-threshold and projection conditions; it does not change these empirical boundaries.

Together, the studies serve complementary roles: [finite-closure foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations) and [Responsibility OS](https://github.com/GhostDriftTheory/responsibility-os-foundations) develop the underlying mathematics; Gray-Zone Assurance derives decision and evidence boundaries for declared models; [CoffeeBench Assurance](https://github.com/GhostDriftTheory/coffeebench-assurance/blob/0e9a4d605bfb3ceaff31fabb581c8ad34a305c5a/REPORT.md) examines related mechanisms in a reproducible business environment; and [Assurance Economics](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/blob/c769ef6d447b037875146431ef7488f3bc0d6ed1/README.md#51-coffeebench-empirical-conditions-for-economic-advantage) studies the conditions under which maintaining equivalent assurance can cost less. The timed CoffeeBench study's total monetary cost remains undetermined. None of these links establishes a new empirical saving or a framework-specific advantage.

### Provenance

This package formalizes and consolidates the v4 gray-zone assurance research. Its source archive, `gray-zone-assurance-research-v4.zip`, has SHA-256 `6c8dbb89e3b51d1108725a44a864b4f232a325891bed456dafbde2e7e9226946`. The original archive's 27 file hashes were checked before formalization. Earlier Z3 checks and finite enumerations are not assumptions of these Lean proofs and are not duplicated in this compact package. The December 2026 extension adds the parameterized sharp-support, exact endpoint, certificate transport/reuse, and backward-viability reuse results inside the existing source files.

Copyright © 2026 AI Assurance, Inc. All rights reserved. No patent license is granted. No copyright license is granted beyond rights required by applicable law or the hosting platform's terms. Lean, Mathlib and their dependencies retain their respective licenses.
