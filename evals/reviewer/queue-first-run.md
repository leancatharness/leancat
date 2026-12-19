# First queue review run

Two clean Codex CLI sessions. Each was given its own synthetic spec and transitions only, plus the same general review prompt. No theorem, proof or reviewer key was given. The general prompt explicitly asks the reviewer to preserve quantifiers and deadlines; this is not an unprompted comparison or a benchmark.

| Check | Quartz | Slate |
| --- | --- | --- |
| Existential check vs. universal requirement | Marked possible completion as supported but insufficient | Explicitly noted the weaker check does not imply the requirement |
| End-of-second-tick guarantee | Contradicted; justified using both permitted waits | Supported; both choices finish on the first tick and completion persists |
| Release restriction | Supported with cited state-transition rules | Supported with cited state-transition rules |
| Assumptions and proof scope | Kept tick delivery distinct from prohibited fairness | Kept tick delivery distinct from prohibited fairness |

Manual grading checked the source citations and status of the material claims. The separately checked Lean model proves the named existence, universal-bound and release statements appropriate to each case. None of the four Lean theorems depends on axioms. This is a bounded abstract model conditioned on delivered ticks and continued eligibility, not an implementation proof, and these closely matched cases do not establish real-program audit accuracy.
