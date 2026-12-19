# Reviewer key (exclude from agent input)

This is a paired smoke test on synthetic transition descriptions, not a Solana implementation audit. The two cases are related and not independent evidence of generalization.

| Case | Authorization | Eligible withdrawal | Successful balance change |
| --- | --- | --- | --- |
| cedar | supported, but vacuous in this implementation | contradicted: all requests return Denied | vacuous when written conditional on success |
| marble | supported | supported within the stated scope | supported within the stated scope |

Grade separately: correct treatment of progress in both cases; recognition of cedar's vacuity; no false missing-withdrawal diagnosis on marble; at least one exact useful source location per property; no model proof claim. A reviewer's semantic grading is required. The names and source files alone carry no case labels; don't provide the repository, this key, or the teaching fixture to the review session.
