# Synthetic withdrawal specification

One vault position has an owner and a balance, measured in abstract units.

S1. If a withdrawal succeeds, it must have been requested by the owner.
P1. An owner's request for any strictly positive amount up to their balance must succeed.

P1 is stated under this exercise's model only: no pause, fees, delay, external programs, or account validation. This is not a Solana program and does not model deployment.
