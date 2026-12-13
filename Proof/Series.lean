module

public import Proof.Machine
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open PowerSeries PowerSeries.WithPiTopology Filter Finset
open scoped Topology

namespace StrictCheck
noncomputable section

def q (n : ℕ) := (Nat.Partition.distincts n).card
def Q : ℤ⟦X⟧ := PowerSeries.mk (fun n => (q n : ℤ))
abbrev E := pentagonalSeries ℤ

theorem series_identity : E * Q = expand 2 (by decide) E := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hQ : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i+1)) Q := by
    simpa [Q, q, Nat.Partition.countRestricted_two, Finset.sum_range_succ]
      using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (show 0 < 2 by decide)
  have hp := (hasProd_one_sub_X_pow ℤ).mul hQ
  have hf : (fun n : ℕ => (1 - X ^ (n+1) : ℤ⟦X⟧) * (1 + X ^ (n+1))) =
      (fun n : ℕ => expand 2 (by decide) (1 - X ^ (n+1) : ℤ⟦X⟧)) := by
    ext1 i
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, mul_comm 2, pow_mul]
    ring
  rw [hf] at hp
  apply hp.unique
  rw [HasProd, tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [coeff_prod_one_sub_X_pow_eventually_eq ℤ (n/2)] with s hs
  rw [← map_prod, coeff_expand, coeff_expand, hs]

private theorem expo_def (i : ℕ) : expo i = pentagonal ((i : ℤ)-320) := by
  rw [pentagonal_def]
  rfl

private theorem coeff_expo (i : ℕ) : coeff (expo i) E = sign i := by
  rw [expo_def, coeff_pentagonalSeries_pentagonal]
  unfold sign
  split
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr (by omega))]
    rfl
  · rw [Int.negOnePow_odd _ (Int.odd_iff.mpr (by omega))]
    rfl

private theorem expo_inj : Function.Injective expo := by
  intro i j he
  rw [expo_def, expo_def, pentagonal_inj] at he
  omega

private theorem support {j : ℕ} (hj : j ≤ bound) (hz : coeff j E ≠ 0) :
    j ∈ (range 641).image expo := by
  have hs : j ∈ Set.range pentagonal := by
    by_contra hh
    exact hz (coeff_pentagonalSeries_eq_zero ℤ hh)
  obtain ⟨k, rfl⟩ := hs
  have hlo : (-320 : ℤ) ≤ k := by
    by_contra! h
    have hk := pentagonal_strictAntiOn (show k ∈ Set.Iic (0 : ℤ) from by
      simp only [Set.mem_Iic]; omega) (show (-320 : ℤ) ∈ Set.Iic (0 : ℤ) by decide) h
    have : bound < pentagonal (-320) := by rw [pentagonal_def]; decide
    omega
  have hhi : k ≤ (320 : ℤ) := by
    by_contra! h
    have hk := pentagonal_strictMonoOn (show (320 : ℤ) ∈ Set.Ici (0 : ℤ) by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simp only [Set.mem_Ici]; omega) h
    have : bound < pentagonal 320 := by rw [pentagonal_def]; decide
    omega
  refine mem_image.mpr ⟨(k+320).toNat, mem_range.mpr (by omega), ?_⟩
  rw [expo_def, show (((k+320).toNat : ℕ) : ℤ)-320 = k by omega]

private theorem sparse {n : ℕ} (hn : n ≤ bound) (f : ℕ → ℤ) :
    (∑ j ∈ range (n+1), coeff j E * f j) =
    ∑ i ∈ range 641, if expo i ≤ n then sign i * f (expo i) else 0 := by
  let S := (range (n+1)) ∩ ((range 641).image expo)
  have h₁ : S ⊆ range (n+1) := inter_subset_left
  have h₂ : S ⊆ (range 641).image expo := inter_subset_right
  calc
    _ = ∑ j ∈ S, coeff j E * f j := by
      symm
      apply sum_subset h₁
      intro j hj h
      have h0 : coeff j E = 0 := by
        by_contra h'
        exact h (mem_inter.mpr ⟨hj, support (by have := mem_range.mp hj; omega) h'⟩)
      rw [h0, zero_mul]
    _ = ∑ j ∈ (range 641).image expo, if j ≤ n then coeff j E * f j else 0 := by
      apply sum_subset_zero_on_sdiff h₂
      · intro j hj
        obtain ⟨he, hs⟩ := mem_sdiff.mp hj
        exact ite_eq_right (fun h => hs (mem_inter.mpr ⟨mem_range.mpr (by omega), he⟩))
      · intro j hj
        have h := mem_range.mp (mem_inter.mp hj).1
        simp [show j ≤ n by omega]
    _ = _ := by
      rw [sum_image expo_inj.injOn]
      simp only [coeff_expo]

private theorem fold_as_sum (a : Array ℤ) (n : ℕ) :
    residual a n = ∑ i ∈ range 641, term a n (expo i) (sign i) := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, List.sum_eq_foldl]
  unfold residual terms
  rw [List.foldl_map, List.foldl_map]

private theorem even_coeff (n : ℕ) :
    (∑ j ∈ range (n+1), coeff j E * (if 2*j = n then (1 : ℤ) else 0)) =
      coeff n (expand 2 (by decide) E) := by
  rw [coeff_expand]
  split
  · rename_i h
    rw [sum_eq_single (n / 2)]
    · simp [Nat.mul_div_cancel' h]
    · intro j _ hne
      simp [show 2*j ≠ n by omega]
    · intro he
      have hmem : n/2 ∈ range (n+1) := mem_range.mpr (by omega)
      contradiction
  · rename_i h
    apply sum_eq_zero
    intro j _
    simp [show 2*j ≠ n by omega]

private theorem residual_eq (a : Array ℤ) (n : ℕ) (hn : n ≤ bound) :
    residual a n = coeff n (expand 2 (by decide) E) -
      (∑ j ∈ range (n+1), coeff j E * atIndex a (n-j)) := by
  rw [fold_as_sum, ← even_coeff, sparse hn, sparse hn (fun j => atIndex a (n-j)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold term
  by_cases he : 2 * expo i = n
  · simp [he, show expo i ≤ n by omega]
  · simp [he]

private theorem recurrence (n : ℕ) :
    coeff n (expand 2 (by decide) E) =
      ∑ j ∈ range (n+1), coeff j E * (q (n-j) : ℤ) := by
  rw [← series_identity, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => coeff j E * coeff k Q)]
  simp only [Q, coeff_mk]

theorem identifies {a : Array ℤ} (ha : passes a = true) (n : ℕ) (hn : n ≤ bound) :
    atIndex a n = (q n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hr := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1) n
      (List.mem_range.mpr (show n < bound+1 by omega))
    have hres : residual a n = 0 := eq_of_beq hr
    rw [residual_eq a n hn, recurrence, sub_eq_zero, sum_range_succ', sum_range_succ'] at hres
    have he : coeff 0 E = 1 := by
      have he := coeff_pentagonalSeries_pentagonal ℤ 0
      rw [pentagonal_def, Int.negOnePow_zero] at he
      exact he
    simp only [he, Nat.sub_zero, one_mul] at hres
    have ht : (∑ j ∈ range n, coeff (j+1) E * (q (n-(j+1)) : ℤ)) =
        ∑ j ∈ range n, coeff (j+1) E * atIndex a (n-(j+1)) := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [ih (n-(j+1)) (by omega) (by omega)]
    rw [ht] at hres
    exact (add_left_cancel hres).symm

end
end StrictCheck
