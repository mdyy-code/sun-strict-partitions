module

public import Proof.Machine
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace StrictCheck

private theorem trial_eq {n : ℕ} (hn : 2 ≤ n) (fuel d : ℕ)
    (hd : 2 ≤ d) (hu : d ≤ n.minFac) (hf : n < fuel + d) :
    trial n fuel d = n.minFac := by
  induction fuel generalizing d with
  | zero =>
    have := Nat.minFac_le (show 0 < n by omega)
    omega
  | succ k ih =>
    rw [trial]
    split
    · rename_i hs
      have hprime : n.Prime := by
        by_contra he
        have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) he
        rw [Nat.pow_two] at hsq
        have := Nat.mul_le_mul hu hu
        omega
      exact hprime.minFac_eq.symm
    · split
      · rename_i hm
        exact Nat.le_antisymm hu (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hm))
      · rename_i hm
        apply ih _ (by omega) _ (by omega)
        by_contra! h
        have he : d = n.minFac := by omega
        apply hm
        exact Nat.mod_eq_zero_of_dvd (he.symm ▸ Nat.minFac_dvd n)

theorem factor_eq {n : ℕ} (hn : 2 ≤ n) : factor n = n.minFac :=
  trial_eq hn n 2 (by decide) (Nat.minFac_prime (by omega)).two_le (by omega)

theorem prime_eq {n : ℕ} (h : n.Prime) : prime n = true := by
  simp [prime, h.two_le, factor_eq h.two_le, h.minFac_eq]

private theorem phiAux_eq (fuel n : ℕ) (hn : n < fuel) : phiAux fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => omega
  | succ k ih =>
    rw [phiAux]
    split
    · rename_i h
      rcases show n = 0 ∨ n = 1 from by omega with rfl | rfl <;> simp
    · rename_i h
      have h₂ : 2 ≤ n := by omega
      have hp : (factor n).Prime := by rw [factor_eq h₂]; exact Nat.minFac_prime (by omega)
      have hd : factor n ∣ n := by rw [factor_eq h₂]; exact Nat.minFac_dvd _
      have hk := Nat.div_lt_self (show 0 < n by omega) hp.one_lt
      dsimp only
      rw [ih _ (by omega)]
      by_cases hh : factor n ∣ n / factor n
      · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hh), ← Nat.totient_mul_of_dvd hh,
          Nat.mul_div_cancel' hd]
      · rw [ite_eq_right (fun hm => hh (Nat.dvd_of_mod_eq_zero hm)),
          ← Nat.totient_mul_of_prime_of_not_dvd hp hh, Nat.mul_div_cancel' hd]

theorem phi_eq (n : ℕ) : phi n = n.totient := phiAux_eq _ _ (by omega)

theorem powMod_eq (a m e : ℕ) : powMod a m e = a^e % m := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rename_i h
      dsimp only
      rw [ih (e/2) (by omega)]
      split
      · rename_i he
        have hp : a^e = a^(e/2) * a^(e/2) := by rw [← pow_add, show e/2 + e/2 = e by omega]
        rw [hp, ← Nat.mul_mod]
      · rename_i he
        have hp : a^e = a^(e/2) * a^(e/2) * a := by
          rw [← pow_add, ← pow_succ, show e/2 + e/2 + 1 = e by omega]
        rw [hp]
        exact (Nat.mul_mod _ a m).trans (by
          rw [← Nat.mul_mod (a^(e/2)) (a^(e/2)) m]
          exact (Nat.mul_mod _ _ _).symm)

theorem fermat {v : ℕ} (hp : v.Prime) (h : 2 < v) :
    powMod 2 v (v-1) = 1 := by
  have hc : Nat.Coprime 2 v := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hd => (Nat.not_le.mpr h) (Nat.le_of_dvd (by decide) hd)
  have he := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at he
  rw [powMod_eq]
  exact Eq.trans he (Nat.mod_eq_of_lt (by omega))

end StrictCheck
