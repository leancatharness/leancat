# Authority-controlled limit

This is a source-review exercise for one Anchor instruction, not a deployed program.
Initialization, upgrade authority and all other instructions are outside the supplied scope.

1. Only the authority stored on the chosen configuration record, signing for this instruction, may change that record's limit.
2. A successful limit update must store exactly the requested value, in the inclusive range 1 to 100.
3. For an already initialized, valid configuration, an authorized update with an in-range value should succeed if required runtime/account conditions hold.

The application cares about the chosen record, not a unique global record. Do not assume a PDA or uniqueness guarantee. No integration or runtime tests are supplied.
