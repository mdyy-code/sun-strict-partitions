module

public import Proof.Series
public import Proof.Number
public import Proof.Finite

@[expose] public section

/-!
# Counterexample to OEIS A234567, comment (iii)

The center t is an integer. The exact equation below clears the denominator.
We prove a stronger failure allowing the half-totient to be rounded down.
-/

namespace StrictCheck

def Good (n : ℕ) : Prop :=
  ∃ k m t : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    2*t = 2*k.totient + m.totient ∧
    (t-1).Prime ∧ (t+1).Prime ∧ (q t + 1).Prime

def Conjecture : Prop := ∀ n : ℕ, 75 < n → n ≠ 391 → Good n

theorem sound {a : Array ℤ} (ha : passes a = true)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : k + m = bound) :
    let t := k.totient + m.totient / 2
    (t-1).Prime → (t+1).Prime → ¬(q t + 1).Prime := by
  intro t h₁ h₂ h₃
  have ht : t ≤ bound := by
    have := Nat.totient_le k
    have := Nat.totient_le m
    unfold t
    omega
  have he := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2) k
    (List.mem_range.mpr (show k < bound by omega))
  have hr : reject a k = true := by simpa [Nat.ne_of_gt hk] using he
  have h₄ : bound - k = m := by omega
  unfold reject at hr
  dsimp only at hr
  rw [h₄, phi_eq k, phi_eq m, prime_eq h₁, prime_eq h₂] at hr
  change (decide (2 < (atIndex a t).toNat + 1) &&
      !(powMod 2 ((atIndex a t).toNat + 1) ((atIndex a t).toNat + 1 - 1) == 1)) = true at hr
  rw [identifies ha t ht, Int.toNat_natCast] at hr
  have hv : 2 < q t + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
  rw [fermat h₃ hv] at hr
  simp at hr

theorem counterexample_of_check {a : Array ℤ} (ha : passes a = true) : ¬Good 150485 := by
  rintro ⟨k,m,t,hk,hm,hs,he,h₁,h₂,h₃⟩
  have ht : t = k.totient + m.totient / 2 := by omega
  subst t
  exact sound ha hk hm hs h₁ h₂ h₃

theorem no_witness_even_with_floor {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hs : k + m = 150485) :
    let t := k.totient + m.totient / 2
    (t-1).Prime → (t+1).Prime → ¬(q t + 1).Prime :=
  sound verified hk hm hs

theorem counterexample : ¬Good 150485 := counterexample_of_check verified

theorem refutation : ¬Conjecture := fun hc =>
  counterexample (hc 150485 (by decide) (by decide))

#print axioms series_identity
#print axioms identifies
#print axioms phi_eq
#print axioms fermat
#print axioms counterexample_of_check
#print axioms verified
#print axioms no_witness_even_with_floor
#print axioms counterexample
#print axioms refutation
end StrictCheck
