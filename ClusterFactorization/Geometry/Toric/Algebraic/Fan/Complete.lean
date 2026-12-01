/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Cone
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Sectors
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

/-!
# The complete regular fan of a validated ray cycle

The adjacent cones are ordered by the winding cut. Their closed direction
intervals cover every direction and overlap only at common endpoints.
-/

public section

open TauCeti.Toric

namespace ClusterFactorization.Fan

attribute [local instance] LinearOrder.toCircularOrder

private theorem covers_direction_keys {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n]
    (g : Fin n → α) (ordered : StrictMono g) (t : α) :
    ∃ i, t ∈ Set.cIcc (g i) (g (finRotate n i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hwrap : g 0 ≤ g (Fin.last n) := ordered.monotone (Fin.zero_le _)
  by_cases hz : g 0 ≤ t
  · let s := Finset.univ.filter fun i : Fin (n + 1) => g i ≤ t
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    let i := s.max' hs
    have hi : g i ≤ t := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨i, ?_⟩
    by_cases hlast : i = Fin.last n
    · rw [hlast, finRotate_last, Set.mem_cIcc, btw_iff]
      exact .inr (.inr ⟨hwrap, hlast ▸ hi⟩)
    · have hsuc : i < finRotate (n + 1) i := (lt_finRotate_iff_ne_last i).mpr hlast
      rw [Set.mem_cIcc, btw_iff]
      refine .inl ⟨hi, le_of_not_gt fun hgt => ?_⟩
      have hj : finRotate (n + 1) i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
      exact (not_le_of_gt hsuc) (s.le_max' _ hj)
  · exact ⟨Fin.last n, by
      rw [finRotate_last, Set.mem_cIcc, btw_iff]
      exact .inr (.inl ⟨le_of_not_ge hz, hwrap⟩)⟩

private theorem not_mem_two_direction_intervals {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n]
    (g : Fin n → α) (ordered : StrictMono g) (t : α) {i j : Fin n}
    (hij : i < j) (hnext : finRotate n i ≠ j) (hprev : finRotate n j ≠ i)
    (hi : t ∈ Set.cIcc (g i) (g (finRotate n i)))
    (hj : t ∈ Set.cIcc (g j) (g (finRotate n j))) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hin : i ≠ Fin.last n := Fin.lt_last_iff_ne_last.mp (hij.trans_le j.le_last)
  have hsi : i < finRotate (n + 1) i := (lt_finRotate_iff_ne_last i).mpr hin
  have hsij : finRotate (n + 1) i < j := by
    have han : (finRotate (n + 1) i).val ≠ j.val := fun h => hnext (Fin.val_injective h)
    rw [coe_finRotate_of_ne_last hin] at han
    rw [Fin.lt_def, coe_finRotate_of_ne_last hin]
    have : i.val < j.val := hij
    omega
  have hi' : g i ≤ t ∧ t ≤ g (finRotate (n + 1) i) := by
    simpa only [Set.mem_cIcc, btw_iff, (ordered hsi).not_ge, and_false, false_and, or_false] using hi
  by_cases hlast : j = Fin.last n
  · subst j
    rw [finRotate_last] at hprev hj
    rw [Set.mem_cIcc, btw_iff] at hj
    rcases hj with hj | hj | hj
    · exact (ordered hsij).not_ge (hj.1.trans hi'.2)
    · have hz : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hprev.symm
      exact (ordered hz).not_ge (hi'.1.trans hj.1)
    · exact (ordered hsij).not_ge (hj.2.trans hi'.2)
  · have hsj : j < finRotate (n + 1) j := (lt_finRotate_iff_ne_last j).mpr hlast
    have hj' : g j ≤ t ∧ t ≤ g (finRotate (n + 1) j) := by
      simpa only [Set.mem_cIcc, btw_iff, (ordered hsj).not_ge, and_false, false_and, or_false] using hj
    exact (ordered hsij).not_ge (hj'.1.trans hi'.2)

private noncomputable def direction (f : Fan) (i : Fin f.rays.size) :=
  directionKey (f.realRay i 0, f.realRay i 1)

private theorem mem_adjacentCone_iff_interval (f : Fan) (i : Fin f.rays.size)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) : x ∈ f.adjacentCone i ↔
    directionKey (x 0, x 1) ∈ Set.cIcc (f.direction i) (f.direction (finRotate _ i)) := by
  let u := f.realRay i
  let v := f.realRay (finRotate _ i)
  have hdiv : 0 < u 0 * v 1 - u 1 * v 0 := (f.realDet_adjacent i).symm ▸ zero_lt_one
  change x ∈ f.adjacentCone i ↔ directionKey (x 0, x 1) ∈
    Set.cIcc (directionKey (u 0, u 1)) (directionKey (v 0, v 1))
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
  have ha : directionKey (x 0, x 1) ∈
      Set.cIcc (f.direction (e a)) (f.direction (e (finRotate _ a))) := by
    rw [eSucc, haa, ← f.mem_adjacentCone_iff_interval i x hx]
    exact hpair.1
  have hb : directionKey (x 0, x 1) ∈
      Set.cIcc (f.direction (e b)) (f.direction (e (finRotate _ b))) := by
    rw [eSucc, hbb, ← f.mem_adjacentCone_iff_interval j x hx]
    exact hpair.2
  rcases lt_or_gt_of_ne hab with h | h
  · exact not_mem_two_direction_intervals (fun k => f.direction (e k)) ordered _ h ha' hb' ha hb
  · exact not_mem_two_direction_intervals (fun k => f.direction (e k)) ordered _ h hb' ha' hb ha

/-- A point strictly between the two rays of an adjacent cone belongs to no other adjacent cone. -/
theorem strictAdjacentCone_not_mem_other (f : Fan) {j k : Fin f.rays.size} (hne : j ≠ k)
    (x : Fin 2 → ℝ)
    (left : 0 < f.realRay j 0 * x 1 - f.realRay j 1 * x 0)
    (right : 0 < x 0 * f.realRay (finRotate _ j) 1 - x 1 * f.realRay (finRotate _ j) 0) :
    x ∉ f.adjacentCone k := by
  intro other
  let u := f.realRay j
  let v := f.realRay (finRotate _ j)
  have hmem : x ∈ f.adjacentCone j ⊓ f.adjacentCone k :=
    ⟨(f.mem_adjacentCone_iff j x).mpr ⟨left.le, right.le⟩, other⟩
  by_cases hnext : finRotate _ j = k
  · subst k
    rw [f.adjacentCone_inf_succ] at hmem
    obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.mp hmem
    change t • v = x at ht
    rw [← ht] at right
    change 0 < t * v 0 * v 1 - t * v 1 * v 0 at right
    ring_nf at right
    norm_num at right
  by_cases hprev : finRotate _ k = j
  · rw [inf_comm, ← hprev, f.adjacentCone_inf_succ, hprev] at hmem
    obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.mp hmem
    change t • u = x at ht
    rw [← ht] at left
    change 0 < u 0 * (t * u 1) - u 1 * (t * u 0) at left
    ring_nf at left
    norm_num at left
  rw [f.adjacentCone_inf_eq_bot hne hnext hprev] at hmem
  have hz : x = 0 := by simpa using hmem
  simp [hz] at left

/-- Distinct adjacent cones do not contain one another. -/
theorem adjacentCone_not_le (f : Fan) {j k : Fin f.rays.size} (hne : j ≠ k) :
    ¬ f.adjacentCone j ≤ f.adjacentCone k := by
  intro hle
  let u := f.realRay j
  let v := f.realRay (finRotate _ j)
  let x := u + v
  have hdet : u 0 * v 1 - u 1 * v 0 = 1 := f.realDet_adjacent j
  have hleft : u 0 * x 1 - u 1 * x 0 = 1 := by
    change u 0 * (u 1 + v 1) - u 1 * (u 0 + v 0) = 1
    linear_combination hdet
  have hright : x 0 * v 1 - x 1 * v 0 = 1 := by
    change (u 0 + v 0) * v 1 - (u 1 + v 1) * v 0 = 1
    linear_combination hdet
  have left : 0 < u 0 * x 1 - u 1 * x 0 := by rw [hleft]; exact zero_lt_one
  have right : 0 < x 0 * v 1 - x 1 * v 0 := by rw [hright]; exact zero_lt_one
  exact f.strictAdjacentCone_not_mem_other hne x left right
    (hle ((f.mem_adjacentCone_iff j x).mpr ⟨left.le, right.le⟩))

/-- No ray of a complete fan lies strictly between the generators of one of its adjacent cones. -/
theorem no_ray_strictly_between (f : Fan) (edge i : Fin f.rays.size)
    (left : 0 < rayDet f.rays[edge] f.rays[i]) (right : 0 < rayDet f.rays[i] f.rays[finRotate _ edge]) :
    False := by
  have different : edge ≠ i := by
    rintro rfl
    rw [rayDet_self] at left
    exact (lt_irrefl _ left)
  have l : 0 < f.realRay edge 0 * f.realRay i 1 - f.realRay edge 1 * f.realRay i 0 := by
    simpa [realRay, rayDet, Matrix.det_fin_two_of, Int.cast_sub, Int.cast_mul, mul_comm] using
      (Int.cast_pos.mpr left : 0 < (rayDet f.rays[edge] f.rays[i] : ℝ))
  have r : 0 < f.realRay i 0 * f.realRay (finRotate _ edge) 1 -
      f.realRay i 1 * f.realRay (finRotate _ edge) 0 := by
    simpa [realRay, rayDet, Matrix.det_fin_two_of, Int.cast_sub, Int.cast_mul, mul_comm] using
      (Int.cast_pos.mpr right : 0 < (rayDet f.rays[i] f.rays[finRotate _ edge] : ℝ))
  exact f.strictAdjacentCone_not_mem_other different (f.realRay i) l r
    ((f.mem_adjacentCone_iff_exists i _).mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩)

/-- The two rays of an adjacent cone cannot lie strictly on opposite sides
of an axis when both rays of that axis are already in the fan. -/
theorem rayDet_adjacent_same_halfPlane (f : Fan) (v : ℤ × ℤ)
    (pos neg : Fin f.rays.size) (hp : f.rays[pos] = v) (hn : f.rays[neg] = -v)
    (i : Fin f.rays.size) :
    let a := rayDet f.rays[i] v
    let b := rayDet f.rays[finRotate _ i] v
    (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  dsimp only
  have one : ¬ (0 < rayDet f.rays[i] v ∧ rayDet f.rays[finRotate _ i] v < 0) := by
    rintro ⟨left, right⟩
    exact f.no_ray_strictly_between i pos (hp.symm ▸ left) (by
      rw [hp, rayDet_flip v]
      omega)
  have other : ¬ (rayDet f.rays[i] v < 0 ∧ 0 < rayDet f.rays[finRotate _ i] v) := by
    rintro ⟨left, right⟩
    apply f.no_ray_strictly_between i neg
    · rw [hn, ← neg_one_zsmul v, rayDet_smul_right, neg_one_mul]
      exact neg_pos.mpr left
    · rw [hn, ← neg_one_zsmul v, rayDet_smul_left, neg_one_mul, rayDet_flip v, neg_neg]
      exact right
  omega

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

/-- The cones of the generated fan are the faces of its adjacent cones. -/
theorem mem_toToricFan_cones (f : Fan) {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    σ ∈ f.toToricFan.cones ↔ ∃ j, σ.IsFaceOf (f.adjacentCone j) := by
  unfold toToricFan
  rw [TauCeti.Toric.Fan.mem_ofCones_cones]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨_, ⟨j, rfl⟩, h⟩⟩

/-- The generated Tau Ceti fan is complete. -/
theorem isComplete_toToricFan (f : Fan) : f.toToricFan.IsComplete := by
  apply (TauCeti.Toric.Fan.isComplete_iff _).mpr
  intro x
  obtain ⟨i, hi⟩ := f.exists_mem_adjacentCone x
  exact ⟨f.adjacentCone i, f.adjacentCone_mem_toToricFan i, hi⟩

/-- A fan containing the cones of a complete ray-cycle fan is that same fan. -/
theorem toToricFan_eq_of_cones_subset (f : Fan)
    {Ψ : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))}
    (hsub : f.toToricFan.cones ⊆ Ψ.cones) : f.toToricFan = Ψ := by
  let Φ := f.toToricFan
  classical
  apply TauCeti.Toric.Fan.ext
  refine Set.Subset.antisymm hsub ?_
  intro σ hσ
  have htoric := Ψ.isToricCone hσ
  let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) htoric.fg
  let x := ((Int.castAddHom ℝ).compLeft (Fin 2))
    (∑ ρ ∈ A, primitiveGenerator Ψ.lattice htoric ρ)
  have hx : x ∈ σ := by
    dsimp only [x]
    rw [map_sum]
    exact Submodule.sum_mem _ fun ρ _ =>
      ρ.val.isFaceOf.le (primitiveGenerator_mem Ψ.lattice htoric ρ)
  obtain ⟨τ, hτ, hxt⟩ := (TauCeti.Toric.Fan.isComplete_iff Φ).1 f.isComplete_toToricFan x
  have hle := htoric.le_of_isFaceOf_of_sum_primitiveGenerator_mem Ψ.lattice
    (Ψ.inf_isFaceOf_left hσ (hsub hτ)) (show x ∈ σ ⊓ τ from ⟨hx, hxt⟩)
  exact Φ.mem_of_isFaceOf hτ (Ψ.isFaceOf_of_le (hsub hτ) hσ (hle.trans inf_le_right))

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
    obtain ⟨j, hface⟩ := f.mem_toToricFan_cones.mp ρ.val.property
    let ray : ToricRay (f.adjacentCone j) := ⟨⟨ρ.val.val, hface⟩, ρ.property⟩
    have hgen : IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ray z :=
      isPrimitiveGenerator_iff.mpr ⟨hmem, hprim⟩
    obtain ⟨k, hk⟩ := f.exists_intRay_isPrimitiveGenerator j ray
    have hray : IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) ray.toPointedCone :=
      (f.isRegular_adjacentCone j).toIsToricCone.face ray.val
    exact ⟨k, IsPrimitiveGenerator.unique (isIntegralLattice_intCast 2) hray.salient hk hgen⟩

end ClusterFactorization.Fan
