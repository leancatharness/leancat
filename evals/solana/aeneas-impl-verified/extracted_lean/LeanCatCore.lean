/-
  Aeneas-style extracted Lean 4 functional core for `aeneas_impl_verified`.
  Pure, total definitions with zero `sorry`, zero `axiom`, and zero `@[extern]`.
-/

namespace LeanCatCore

def U64_MAX : Nat := 18446744073709551615
def MIN_VAULT_LIMIT : Nat := 1
def MAX_VAULT_LIMIT : Nat := 10000

/-- Aeneas-extracted pure withdrawal transition (`withdraw_core`). -/
def withdraw_core (balance : Nat) (amount : Nat) : Option Nat :=
  if amount = 0 then
    none
  else if amount <= balance then
    some (balance - amount)
  else
    none

/-- Aeneas-extracted pure deposit transition (`deposit_core`). -/
def deposit_core (balance : Nat) (amount : Nat) : Option Nat :=
  if amount = 0 then
    none
  else if balance + amount <= U64_MAX then
    some (balance + amount)
  else
    none

/-- Aeneas-extracted pure max-limit update (`set_max_limit_core`). -/
def set_max_limit_core (next_limit : Nat) : Option Nat :=
  if MIN_VAULT_LIMIT <= next_limit ∧ next_limit <= MAX_VAULT_LIMIT then
    some next_limit
  else
    none

end LeanCatCore
