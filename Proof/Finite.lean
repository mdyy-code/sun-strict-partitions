module

public import Proof.Machine
public meta import Proof.Machine

@[expose] public section

namespace StrictCheck

theorem verified : passes (generated bound) = true := by native_decide

#print axioms verified
end StrictCheck
