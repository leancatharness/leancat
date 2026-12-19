namespace LeanCat

structure Position where
  owner : Nat
  balance : Nat

def Eligible (v : Position) (caller amount : Nat) : Prop :=
  caller = v.owner ∧ 0 < amount ∧ amount ≤ v.balance

instance (v : Position) (caller amount : Nat) : Decidable (Eligible v caller amount) := by
  unfold Eligible
  infer_instance

-- Synthetic baseline: the implementation never returns a successful withdrawal.
def baselineWithdraw (_v : Position) (_caller _amount : Nat) : Option Nat :=
  none

def revisedWithdraw (v : Position) (caller amount : Nat) : Option Nat :=
  if Eligible v caller amount then some (v.balance - amount) else none

theorem baseline_only_owner (v : Position) (caller amount remaining : Nat)
    (h : baselineWithdraw v caller amount = some remaining) :
    caller = v.owner := by
  simp [baselineWithdraw] at h

-- Proves that an eligible request can exist, yet no outcome succeeds.
theorem baseline_missing_progress :
    ∃ v : Position, ∃ caller amount : Nat, Eligible v caller amount ∧
      ¬ ∃ remaining, baselineWithdraw v caller amount = some remaining := by
  refine ⟨⟨1, 5⟩, 1, 2, ?_, ?_⟩
  · decide
  · simp [baselineWithdraw]

theorem revised_only_owner (v : Position) (caller amount remaining : Nat)
    (h : revisedWithdraw v caller amount = some remaining) :
    caller = v.owner := by
  by_cases eligible : Eligible v caller amount
  · exact eligible.1
  · simp [revisedWithdraw, eligible] at h

theorem revised_eligible_withdraws (v : Position) (caller amount : Nat)
    (h : Eligible v caller amount) :
    revisedWithdraw v caller amount = some (v.balance - amount) := by
  simp [revisedWithdraw, h]

#print axioms baseline_only_owner
#print axioms baseline_missing_progress
#print axioms revised_only_owner
#print axioms revised_eligible_withdraws

end LeanCat
