namespace LeanCat

inductive Policy where
  | optional | required
  deriving DecidableEq

def tick (policy : Policy) (released complete work : Bool) : Bool :=
  complete || (released && (work || decide (policy = .required)))

def byTwo (policy : Policy) (released a b : Bool) : Bool :=
  tick policy released (tick policy released false a) b

def SomeSchedule (policy : Policy) : Prop :=
  ∃ a b : Bool, byTwo policy true a b = true

def EverySchedule (policy : Policy) : Prop :=
  ∀ a b : Bool, byTwo policy true a b = true

theorem optional_some_schedule : SomeSchedule .optional := by
  exact ⟨true, false, rfl⟩

theorem optional_not_every_schedule : ¬ EverySchedule .optional := by
  intro guarantee
  have bad := guarantee false false
  change false = true at bad
  cases bad

theorem required_every_schedule : EverySchedule .required := by
  intro a b
  cases a <;> cases b <;> rfl

theorem queue_only_released (policy : Policy) (a b : Bool) :
    byTwo policy false a b = false := by
  cases policy <;> cases a <;> cases b <;> rfl

#print axioms optional_some_schedule
#print axioms optional_not_every_schedule
#print axioms required_every_schedule
#print axioms queue_only_released

end LeanCat
