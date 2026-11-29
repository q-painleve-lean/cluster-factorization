/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Fan.Cone
public import ClusterFactorization.Fan.Sectors
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

/-!
# The complete regular fan of a validated ray cycle

The adjacent cones are ordered by the winding cut. Their closed direction
intervals cover every direction and overlap only at common endpoints.
-/

public section

open TauCeti.Toric

namespace ClusterFactorization.Fan

private def closedCyclicInterval {α : Type*} [LinearOrder α] (a b x : α) : Prop :=
  if a < b then a ≤ x ∧ x ≤ b else a ≤ x ∨ x ≤ b

private theorem covers_direction_keys {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n]
    (g : Fin n → α) (ordered : StrictMono g) (t : α) :
    ∃ i, closedCyclicInterval (g i) (g (finRotate n i)) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hwrap : ¬ g (Fin.last n) < g 0 := not_lt_of_ge (ordered.monotone (Fin.zero_le _))
  by_cases hz : g 0 ≤ t
  · let s := Finset.univ.filter fun i : Fin (n + 1) => g i ≤ t
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    let i := s.max' hs
    have hi : g i ≤ t := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨i, ?_⟩
    by_cases hlast : i = Fin.last n
    · rw [hlast, finRotate_last, closedCyclicInterval, ite_eq_right hwrap] at ⊢
      exact .inl (hlast ▸ hi)
    · have hsuc : i < finRotate (n + 1) i := (lt_finRotate_iff_ne_last i).mpr hlast
      rw [closedCyclicInterval, ite_eq_left (ordered hsuc)]
      refine ⟨hi, le_of_not_gt fun hgt => ?_⟩
      have hj : finRotate (n + 1) i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
      exact (not_le_of_gt hsuc) (s.le_max' _ hj)
  · exact ⟨Fin.last n, by
      rw [finRotate_last, closedCyclicInterval, ite_eq_right hwrap]
      exact .inr (le_of_not_ge hz)⟩

private theorem not_mem_two_direction_intervals {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n]
    (g : Fin n → α) (ordered : StrictMono g) (t : α) {i j : Fin n}
    (hij : i < j) (hnext : finRotate n i ≠ j) (hprev : finRotate n j ≠ i)
    (hi : closedCyclicInterval (g i) (g (finRotate n i)) t)
    (hj : closedCyclicInterval (g j) (g (finRotate n j)) t) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hin : i ≠ Fin.last n := Fin.lt_last_iff_ne_last.mp (hij.trans_le j.le_last)
  have hsi : i < finRotate (n + 1) i := (lt_finRotate_iff_ne_last i).mpr hin
  have hsij : finRotate (n + 1) i < j := by
    have han : (finRotate (n + 1) i).val ≠ j.val := fun h => hnext (Fin.val_injective h)
    rw [coe_finRotate_of_ne_last hin] at han
    rw [Fin.lt_def, coe_finRotate_of_ne_last hin]
    have : i.val < j.val := hij
    omega
  rw [closedCyclicInterval, ite_eq_left (ordered hsi)] at hi
  by_cases hlast : j = Fin.last n
  · subst j
    rw [finRotate_last] at hprev hj
    have hwrap := not_lt_of_ge (ordered.monotone (Fin.zero_le (Fin.last n)))
    rw [closedCyclicInterval, ite_eq_right hwrap] at hj
    rcases hj with hj | hj
    · exact (ordered hsij).not_ge (hj.trans hi.2)
    · have hz : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hprev.symm
      exact (ordered hz).not_ge (hi.1.trans hj)
  · have hsj : j < finRotate (n + 1) j := (lt_finRotate_iff_ne_last j).mpr hlast
    rw [closedCyclicInterval, ite_eq_left (ordered hsj)] at hj
    exact (ordered hsij).not_ge (hj.1.trans hi.2)

private noncomputable def direction (f : Fan) (i : Fin f.rays.size) :=
  directionKey (f.realRay i 0, f.realRay i 1)

private theorem mem_adjacentCone_iff_interval (f : Fan) (i : Fin f.rays.size)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) : x ∈ f.adjacentCone i ↔
    closedCyclicInterval (f.direction i) (f.direction (finRotate _ i))
      (directionKey (x 0, x 1)) := by
  let u := f.realRay i
  let v := f.realRay (finRotate _ i)
  have hdiv : 0 < u 0 * v 1 - u 1 * v 0 := (f.realDet_adjacent i).symm ▸ zero_lt_one
  change x ∈ f.adjacentCone i ↔ closedCyclicInterval (directionKey (u 0, u 1))
    (directionKey (v 0, v 1)) (directionKey (x 0, x 1))
  rw [closedCyclicInterval, ← inDirectionInterval_iff (u 0, u 1) (v 0, v 1) (x 0, x 1) hdiv]
  constructor
  · intro hm
    obtain ⟨a, b, ha, hb, heq⟩ := (f.mem_adjacentCone_iff_exists i x).mp hm
    have hab : 0 < a ∨ 0 < b := by
      by_contra! hn
      have ea : a = 0 := le_antisymm hn.1 ha
      have eb : b = 0 := le_antisymm hn.2 hb
      exact hx (by simpa [ea, eb] using heq.symm)
    have hcomb := inDirectionInterval_of_combination (u 0, u 1) (v 0, v 1) hdiv ha hb hab
    have e0 := congrFun heq 0
    have e1 := congrFun heq 1
    change a * u 0 + b * v 0 = x 0 at e0
    change a * u 1 + b * v 1 = x 1 at e1
    simpa only [e0, e1] using hcomb
  · intro hin
    exact (f.mem_adjacentCone_iff i x).mpr
      (areas_nonneg_of_inDirectionInterval (u 0, u 1) (v 0, v 1) (x 0, x 1) hdiv hin)

private theorem direction_sorted (f : Fan) : ∃ cut : Fin f.rays.size,
    StrictMono (fun i => f.direction (finCycle (finRotate _ cut) i)) := by
  simpa [direction, realRay] using f.exists_strictMono_direction ℝ

private theorem finCycle_commutes_rotate {n : ℕ} (cut i : Fin n) :
    finCycle cut (finRotate n i) = finRotate n (finCycle cut i) := by
  have := cut.neZero
  simp [add_right_comm]

/-- The cones spanned by successive input rays cover the real plane. -/
theorem exists_mem_adjacentCone (f : Fan) (x : Fin 2 → ℝ) :
    ∃ j, x ∈ f.adjacentCone j := by
  by_cases hx : x = 0
  · exact ⟨f.first, hx ▸ (f.adjacentCone f.first).zero_mem⟩
  obtain ⟨cut, ordered⟩ := f.direction_sorted
  have := cut.neZero
  let e := finCycle (finRotate _ cut)
  obtain ⟨i, hi⟩ := covers_direction_keys (fun i => f.direction (e i)) ordered
    (directionKey (x 0, x 1))
  exact ⟨e i, (f.mem_adjacentCone_iff_interval (e i) x hx).mpr
    (by simpa only [e, finCycle_commutes_rotate] using hi)⟩

/-- Nonconsecutive, distinct cones meet at the origin. -/
theorem adjacentCone_inf_eq_bot (f : Fan) {i j : Fin f.rays.size}
    (hne : i ≠ j) (hnext : finRotate _ i ≠ j) (hprev : finRotate _ j ≠ i) :
    f.adjacentCone i ⊓ f.adjacentCone j = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hmem
  have hpair : x ∈ f.adjacentCone i ∧ x ∈ f.adjacentCone j := hmem
  suffices x = 0 by simp [this]
  by_contra hx
  obtain ⟨cut, ordered⟩ := f.direction_sorted
  have := cut.neZero
  let e := finCycle (finRotate _ cut)
  have eSucc (k : Fin f.rays.size) : e (finRotate _ k) = finRotate _ (e k) :=
    finCycle_commutes_rotate _ _
  let a := e.symm i
  let b := e.symm j
  have haa : e a = i := e.apply_symm_apply i
  have hbb : e b = j := e.apply_symm_apply j
  have hab : a ≠ b := fun h => hne (by rw [← haa, ← hbb, h])
  have ha' : finRotate _ a ≠ b := fun h => hnext (by
    rw [← haa, ← hbb, ← eSucc, h])
  have hb' : finRotate _ b ≠ a := fun h => hprev (by
    rw [← haa, ← hbb, ← eSucc, h])
  have ha : closedCyclicInterval (f.direction (e a)) (f.direction (e (finRotate _ a)))
      (directionKey (x 0, x 1)) := by
    rw [eSucc, haa, ← f.mem_adjacentCone_iff_interval i x hx]
    exact hpair.1
  have hb : closedCyclicInterval (f.direction (e b)) (f.direction (e (finRotate _ b)))
      (directionKey (x 0, x 1)) := by
    rw [eSucc, hbb, ← f.mem_adjacentCone_iff_interval j x hx]
    exact hpair.2
  rcases lt_or_gt_of_ne hab with h | h
  · exact not_mem_two_direction_intervals (fun k => f.direction (e k)) ordered _ h ha' hb' ha hb
  · exact not_mem_two_direction_intervals (fun k => f.direction (e k)) ordered _ h hb' ha' hb ha

private theorem adjacentCone_inf_isFaceOf_left (f : Fan) (i j : Fin f.rays.size) :
    (f.adjacentCone i ⊓ f.adjacentCone j).IsFaceOf (f.adjacentCone i) := by
  by_cases h : i = j
  · subst j
    rw [inf_idem]
  by_cases hnext : finRotate _ i = j
  · subst j
    exact (f.adjacentCone_inf_succ_isFaceOf i).1
  by_cases hprev : finRotate _ j = i
  · subst i
    rw [inf_comm]
    exact (f.adjacentCone_inf_succ_isFaceOf j).2
  rw [f.adjacentCone_inf_eq_bot h hnext hprev]
  exact (f.isRegular_adjacentCone i).toIsToricCone.salient.bot_isFaceOf

/-- The Tau Ceti fan generated by the adjacent cones of a validated ray cycle. -/
noncomputable def toToricFan (f : Fan) :
    TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  TauCeti.Toric.Fan.ofCones (isIntegralLattice_intCast 2) (Set.range f.adjacentCone)
    (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact (f.isRegular_adjacentCone i).toIsToricCone)
    (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact f.adjacentCone_inf_isFaceOf_left i j)

/-- Each cone in the generated fan is regular for the integer lattice. -/
theorem isRegular_toToricFan (f : Fan) : f.toToricFan.IsRegular := by
  unfold toToricFan
  apply (TauCeti.Toric.Fan.isRegular_ofCones_iff ..).2
  rintro _ ⟨i, rfl⟩
  exact f.isRegular_adjacentCone i

/-- Each generating cone is a member of the constructed fan. -/
theorem adjacentCone_mem_toToricFan (f : Fan) (i : Fin f.rays.size) :
    f.adjacentCone i ∈ f.toToricFan.cones :=
  (TauCeti.Toric.Fan.subset_ofCones_cones _ _ _ _ _) ⟨i, rfl⟩

/-- The generated Tau Ceti fan is complete. -/
theorem isComplete_toToricFan (f : Fan) : f.toToricFan.IsComplete := by
  apply (TauCeti.Toric.Fan.isComplete_iff _).mpr
  intro x
  obtain ⟨i, hi⟩ := f.exists_mem_adjacentCone x
  exact ⟨f.adjacentCone i, f.adjacentCone_mem_toToricFan i, hi⟩

/-- The primitive generators of the one-dimensional cones of the fan are
exactly the input lattice vectors. -/
theorem primitive_rays_toToricFan (f : Fan) (z : Fin 2 → ℤ) :
    (∃ j : Fin f.rays.size, f.intRay j = z) ↔
      ∃ ρ : f.toToricFan.Ray,
        ((Int.castAddHom ℝ).compLeft (Fin 2)) z ∈ ρ.val.val ∧ TauCeti.IsPrimitive z := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨ρ, hρ⟩ := f.exists_adjacentRay_isPrimitiveGenerator j
    let σ : f.toToricFan.cones := ⟨f.adjacentCone j, f.adjacentCone_mem_toToricFan j⟩
    refine ⟨TauCeti.Toric.Fan.Ray.ofToricRay _ σ ρ, ?_, hρ.isPrimitive⟩
    change ((Int.castAddHom ℝ).compLeft (Fin 2)) (f.intRay j) ∈
      (TauCeti.Toric.Fan.Ray.ofToricRay _ σ ρ).toCone.val
    rw [TauCeti.Toric.Fan.Ray.toCone_ofToricRay]
    exact hρ.mem
  · rintro ⟨ρ, hmem, hprim⟩
    have hcone := ρ.val.property
    unfold toToricFan at hcone
    rw [TauCeti.Toric.Fan.mem_ofCones_cones] at hcone
    obtain ⟨_, ⟨j, rfl⟩, hface⟩ := hcone
    let ray : ToricRay (f.adjacentCone j) := ⟨⟨ρ.val.val, hface⟩, ρ.property⟩
    have hgen : IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ray z :=
      isPrimitiveGenerator_iff.mpr ⟨hmem, hprim⟩
    obtain ⟨k, hk⟩ := f.exists_intRay_isPrimitiveGenerator j ray
    have hray : IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) ray.toPointedCone :=
      (f.isRegular_adjacentCone j).toIsToricCone.face ray.val
    exact ⟨k, IsPrimitiveGenerator.unique (isIntegralLattice_intCast 2) hray.salient hk hgen⟩

end ClusterFactorization.Fan
