# First selected-source review

A fresh Codex session reviewed exactly the synthetic Anchor-shaped excerpt, the separate state definition, and the written requirements. The review runner did not build the excerpt or inspect any deployment. The excerpt is intentionally not a runnable program.

Manual checks of the draft:

- Distinguished signer status from matching the stored authority. Cited the signer field and the has-one account constraint separately, including the state field in the other Rust file.
- Correctly stated that a successful update stores the requested value including 1 and 100. Cited the handler guard and assignment.
- Labeled eligible success as conditional on valid, initialized accounts and standard runtime validation/persistence. Flagged initialization reachability as unknown instead of inventing a PDA, claiming vacuity, or inferring actual deployed behavior.
- Kept all results at source-review scope. No Lean proof, macro expansion, binary, network interaction, or independent production audit is claimed.

One smoke test on clean source does not establish review accuracy on real programs.
