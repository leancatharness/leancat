# LEAN CAT review playbook

## 1. Read
Identify the actors, assets, authority, entrypoints, and external dependencies.
Locate each protocol promise in the spec and the relevant implementation location, if available. Mark unsupported or disputed promises instead of guessing.

## 2. Propose a proof plan
For every property record:

- ID, plain-English guarantee, priority, and why it matters.
- Evidence (file and line), relevant action, and affected principal or asset.
- Exact quantified state, conditions, and expected outcome.
- Which assumptions are policy choices and which still need evidence.
- Proof target: reference model, implementation, or deployment. Do not conflate them.
- One ordinary, eligible case that should exercise the property and show it isn't empty.

Ask whether any promised operation can never succeed. Distinguish authorization (who may do it) from progress (whether eligible users can do it). Keep the quantifier and deadline intact: a possible success is not a guarantee for every permitted execution. Treat any added fairness or progress assumption as a separate review decision. Have the reviewer approve the properties before any proof run.

## 3. Check
Use reviewed definitions and a pinned Lean version. Keep theorem statements and assumptions fixed during proof work. Record the theorem statement, its dependencies and axioms, and the tool result. A proof failure is not by itself evidence of a bug; a separate counterexample is different.

## 4. Report
Separate proved, contradicted, unproved, and not modeled. Include evidence linking model and source if it exists. For this demo there is no implementation or on-chain claim.
