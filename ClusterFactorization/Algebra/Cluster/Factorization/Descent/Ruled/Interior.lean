/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.State
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Hirzebruch.Shear
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Mutation

import Mathlib.Data.Multiset.MapFold

/-! # Interior section pivots in a ruled source -/

public section

namespace ClusterFactorization.Descent

open PresentationShape

/-- The mutated source and its marked base, indexed by the selected label. -/
structure RuledInteriorMutation (p : PresentationShape) {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (frame : Fan.FrameChange (hirzebruchFan k) base)
    (i : Fin p.labels.size) where
  /-- The ruled refinement transported through the mutation shear. -/
  sheared : side.Sheared frame
  /-- The result of mutating the marked interior center. -/
  mutation : MutationResult p i
  mutation_eq : p.mutate i = .ok mutation
  charge_eq : p.charge i = base.rays[frame.rays side.ray]

/-- Mutate at a label on a selected section and certify the actual sheared base. -/
def RuledInteriorMutation.compute (p : PresentationShape) {k : ℕ} {base : Fan}
    (side : HirzebruchSection k) (frame : Fan.FrameChange (hirzebruchFan k) base)
    (source : Fan.StarPath base p.fan)
    (i : Fin p.labels.size)
    (charge : p.charge i = base.rays[frame.rays side.ray]) :
    RuledInteriorMutation p side frame i := by
  let old := p
  let moved := side.shear frame
  have hrays : moved.fan.rays = base.rays.map (shearRay (old.charge i)) := by
    rw [charge]
    exact moved.rays_eq
  have hop : ∃ j : Fin old.fan.rays.size, old.fan.rays[j] = -old.charge i := by
    obtain ⟨j, hj⟩ := source.ray_survives (frame.rays side.opposite)
    exact ⟨j, hj.trans ((side.opposite_eq frame).trans (congrArg Neg.neg charge.symm))⟩
  let new := source.shear moved.fan (old.charge i) hrays
  let mutation := old.mutateCertified i hop (new.rays_eq ▸ new.fan.smoothCycle)
  exact ⟨moved, mutation.val, mutation.property, charge⟩

namespace RuledInteriorMutation

variable {p : PresentationShape} {k : ℕ} {base : Fan}
  {side : HirzebruchSection k} {frame : Fan.FrameChange (hirzebruchFan k) base}
  {i : Fin p.labels.size} (pivot : RuledInteriorMutation p side frame i)

private theorem rays_eq :
    pivot.sheared.fan.rays = base.rays.map (shearRay (p.charge i)) := by
  rw [pivot.charge_eq]
  exact pivot.sheared.rays_eq

/-- Transport the source refinement with all corner positions retained. -/
def sourcePath (source : Fan.StarPath base p.fan) :
    { path : Fan.StarPath pivot.sheared.fan pivot.mutation.shape.fan // path.edges = source.edges } :=
  pivot.mutation.transportRefinement source pivot.sheared.fan pivot.rays_eq

/-- The inverse-center label in the mutated source. -/
def inverseCenter : Fin pivot.mutation.shape.labels.size :=
  finCongr pivot.mutation.labels_size.symm i

/-- The inverse center lies on the opposite marked section. -/
theorem inverseCharge_eq :
    pivot.mutation.shape.charge pivot.inverseCenter =
      pivot.sheared.fan.rays[pivot.sheared.marking.rays (side.opposite : Fin 4)] := by
  rw [pivot.sheared.oppositeRay_eq, ← pivot.charge_eq]
  exact (pivot.mutation.charges_eq i).trans (by simp [mutateCharges_apply])

variable (source : Fan.StarPath base p.fan)

/-- The inverse label pulls back to the old fiber minus the selected exceptional class. -/
theorem inverseExceptional_eq :
    let old := p
    pivot.mutation.auxiliaryPullback.equivalence (pivot.mutation.shape.exceptional pivot.inverseCenter) =
      source.pullback old.labels.size (base.toricBoundary old.labels.size (frame.rays (hirzebruchFiberRay k))) -
        old.exceptional i := by
  let old := p
  have hf := source.pullback_fiber pivot.sheared.fan (old.charge i) pivot.rays_eq old.labels.size
  have hm := hirzebruchFiber_frame frame old.labels.size side.ray side.ray_isSection
  rw [← pivot.charge_eq] at hm
  rw [hm] at hf
  dsimp only
  rw [inverseCenter, pivot.mutation.auxiliaryPullback.inverseExceptional_eq, ← hf]

/-- The marked fiber is preserved by the mutation. -/
theorem fiber_eq :
    let old := p
    let new := pivot.mutation.shape
    pivot.mutation.auxiliaryPullback.equivalence ((pivot.sourcePath source).val.pullback new.labels.size
      (pivot.sheared.fan.toricBoundary new.labels.size (pivot.sheared.marking.rays (hirzebruchFiberRay side.nextIndex)))) =
    source.pullback old.labels.size (base.toricBoundary old.labels.size (frame.rays (hirzebruchFiberRay k))) := by
  let oldFiber := frame.rays (hirzebruchFiberRay k)
  let newFiber := pivot.sheared.marking.rays (hirzebruchFiberRay side.nextIndex)
  let index : Fin base.rays.size ≃ Fin pivot.sheared.fan.rays.size :=
    finCongr (by rw [pivot.rays_eq, Array.size_map])
  have hi : newFiber = index oldFiber := Fin.ext (pivot.sheared.position_eq (3 : Fin 4))
  have off : rayDet base.rays[oldFiber] (p.charge i) ≠ 0 := by
    rw [pivot.charge_eq, frame.det_eq]
    cases side with
    | negative k =>
      change rayDet ((k : ℤ), -1) (1, 0) ≠ 0
      simp [rayDet, Matrix.det_fin_two_of]
    | positive k =>
      change rayDet (((k + 1 : ℕ) : ℤ), -1) (-1, 0) ≠ 0
      simp [rayDet, Matrix.det_fin_two_of]
  dsimp only
  change pivot.mutation.auxiliaryPullback.equivalence ((pivot.sourcePath source).val.pullback _
    (pivot.sheared.fan.toricBoundary _ newFiber)) = _
  rw [hi]
  exact pivot.mutation.auxiliaryPullback.offAxisToric_eq source pivot.sheared.fan pivot.rays_eq oldFiber off

/-- The chosen section loses exactly the selected exceptional class. -/
theorem section_eq :
    let old := p
    let new := pivot.mutation.shape
    pivot.mutation.auxiliaryPullback.equivalence ((pivot.sourcePath source).val.pullback new.labels.size
      (pivot.sheared.fan.toricBoundary new.labels.size (pivot.sheared.marking.rays (side.ray : Fin 4)))) =
      source.pullback old.labels.size (base.toricBoundary old.labels.size (frame.rays side.ray)) -
        old.exceptional i := by
  let old := p
  let oldRay := frame.rays side.ray
  let newRay := pivot.sheared.marking.rays (side.ray : Fin 4)
  let index : Fin base.rays.size ≃ Fin pivot.sheared.fan.rays.size :=
    finCongr (by rw [pivot.rays_eq, Array.size_map])
  have hi : newRay = index oldRay := Fin.ext (pivot.sheared.position_eq side.ray)
  have he : source.rayPosition oldRay = old.labels[i] :=
    old.fan.ray_index_injective ((source.rayPosition_ray oldRay).trans pivot.charge_eq.symm)
  dsimp only
  change pivot.mutation.auxiliaryPullback.equivalence ((pivot.sourcePath source).val.pullback _
    (pivot.sheared.fan.toricBoundary _ newRay)) = _
  rw [hi]
  exact pivot.mutation.auxiliaryPullback.selectedToric_eq source pivot.sheared.fan pivot.rays_eq oldRay he

variable (H : p.LatticeCoordinates)

/-- Pull the target line to the actual mutated presentation. -/
def goalClass : pivot.mutation.shape.LatticeCoordinates :=
  pivot.mutation.auxiliaryPullback.equivalence.symm (H)

theorem goalClass_def : pivot.goalClass H = pivot.mutation.auxiliaryPullback.equivalence.symm H := by
  unfold goalClass
  rfl

/-- The computed degrees and multiplicities in the new marked ruled basis. -/
def coefficients : HirzebruchCoordinates (pivot.sourcePath source).val.edges.length pivot.mutation.shape.labels.size :=
  hirzebruchPathCoefficients pivot.mutation.shape side.nextIndex pivot.sheared.marking
    (pivot.sourcePath source).val (pivot.goalClass H)

theorem coefficients_def : pivot.coefficients source H =
    hirzebruchPathCoefficients pivot.mutation.shape side.nextIndex pivot.sheared.marking
      (pivot.sourcePath source).val (pivot.goalClass H) := by
  unfold coefficients
  rfl

/-- Pairing with the new goal class agrees with pairing against the pullback in the old lattice. -/
theorem goalClass_pairing (x : pivot.mutation.shape.LatticeCoordinates) :
    let old := p
    let new := pivot.mutation.shape
    (new.fan.gram new.labels.size).toBilin' (pivot.goalClass H) x =
      (old.fan.gram old.labels.size).toBilin' (H) (pivot.mutation.auxiliaryPullback.equivalence x) := by
  simpa only [goalClass_def, LinearEquiv.apply_symm_apply] using
    (pivot.mutation.auxiliaryPullback.pairing (pivot.mutation.auxiliaryPullback.equivalence.symm (H)) x).symm

private theorem sourcePath_rayData (j : Fin 4) :
    let path := (pivot.sourcePath source).val
    (source.rayPosition (frame.rays j)).val =
      (path.rayPosition (pivot.sheared.marking.rays j)).val ∧
    ∀ c : Fin source.edges.length, source.rayIncidence (frame.rays j) c =
      path.rayIncidence (pivot.sheared.marking.rays j)
        (finCongr (congrArg List.length (pivot.sourcePath source).property.symm) c) := by
  have size : base.rays.size = pivot.sheared.fan.rays.size := by rw [pivot.rays_eq, Array.size_map]
  have marked : finCongr size (frame.rays j) = pivot.sheared.marking.rays j :=
    Fin.ext (pivot.sheared.position_eq j).symm
  have data := source.rayData_eq_of_edges (pivot.sourcePath source).val size
    (pivot.sourcePath source).property.symm (frame.rays j)
  rw [marked] at data
  exact data

/-- Each corner retains its incidence with every marked base ray. -/
theorem retainedCorner_incidence (j : Fin 4) (c : Fin source.edges.length) :
    (pivot.sourcePath source).val.rayIncidence (pivot.sheared.marking.rays j)
      (finCongr (congrArg List.length (pivot.sourcePath source).property.symm) c) =
    source.rayIncidence (frame.rays j) c :=
  ((pivot.sourcePath_rayData source j).2 c).symm

/-- The ordered refinement keeps proper corners proper after a label pivot. -/
theorem retainedCorner_proper (c : Fin source.edges.length)
    (proper : IsProperCenter p source (.inl c)) :
    IsProperCenter pivot.mutation.shape (pivot.sourcePath source).val
      (.inl (finCongr (congrArg List.length (pivot.sourcePath source).property.symm) c)) := by
  let path := (pivot.sourcePath source).val
  let edges := (pivot.sourcePath source).property.symm
  let e := finCongr (congrArg List.length edges)
  have size : base.rays.size = pivot.sheared.fan.rays.size := by rw [pivot.rays_eq, Array.size_map]
  apply (isProperCenter_inl _ path (e c)).mpr
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  exact (source.cornerIncidence_eq_of_edges path size edges j c).symm.trans
    ((isProperCenter_inl p source c).mp proper j)

/-- An unselected label stays on the corresponding marked base ray. -/
theorem retainedLabel_onBaseRay (j : Fin 4) (m : Fin p.labels.size) (other : m ≠ i) :
    OnBaseRay pivot.mutation.shape (pivot.sourcePath source).val (pivot.sheared.marking.rays j)
      (.inr (finCongr pivot.mutation.labels_size.symm m)) ↔
    OnBaseRay p source (frame.rays j) (.inr m) := by
  let q := pivot.mutation.shape
  let path := (pivot.sourcePath source).val
  let size : p.fan.rays.size = q.fan.rays.size := by rw [pivot.mutation.rays_eq, Array.size_map]
  have position : finCongr size (source.rayPosition (frame.rays j)) =
      path.rayPosition (pivot.sheared.marking.rays j) :=
    Fin.ext (pivot.sourcePath_rayData source j).1
  have label : q.labels[finCongr pivot.mutation.labels_size.symm m] = finCongr size p.labels[m] :=
    pivot.mutation.otherLabel_eq m other
  rw [onBaseRay_inr, onBaseRay_inr, label, ← position, Equiv.apply_eq_iff_eq]

/-- The inverse label has moved off the continued section. -/
theorem inverseLabel_offSection :
    ¬ OnBaseRay pivot.mutation.shape (pivot.sourcePath source).val
      (pivot.sheared.marking.rays (side.ray : Fin 4)) (.inr pivot.inverseCenter) := by
  intro h
  have hAxes := pivot.inverseCharge_eq.symm.trans h.charge_eq
  have hRay := pivot.sheared.fan.ray_index_injective hAxes
  have hSide := pivot.sheared.marking.rays.injective hRay
  exact side.opposite_ne_ray hSide

/-- Every retained corner has its old multiplicity. -/
theorem retainedCorner_multiplicity (j : Fin source.edges.length) :
    let k' := finCongr (congrArg List.length (pivot.sourcePath source).property.symm) j
    (pivot.coefficients source H).cornerMultiplicity k' =
      (hirzebruchPathCoefficients p k frame source H).cornerMultiplicity j := by
  let q := pivot.mutation.shape
  let path := (pivot.sourcePath source).val
  let k' := finCongr (congrArg List.length (pivot.sourcePath source).property.symm) j
  have h := pivot.goalClass_pairing H (path.cornerExceptional q.labels.size k')
  have hcorner := pivot.mutation.auxiliaryPullback.cornerExceptional_eq source pivot.sheared.fan pivot.rays_eq j
  change pivot.mutation.auxiliaryPullback.equivalence (path.cornerExceptional q.labels.size k') =
    source.cornerExceptional p.labels.size j at hcorner
  dsimp only at h
  rw [hcorner] at h
  have old := congrFun (hirzebruchPathCoefficients_centers p frame source H) (.inl j)
  simp only [Sum.elim_inl, centerMultiplicity_corner] at old
  exact (hirzebruchPathCoefficients_corner q side.nextIndex pivot.sheared.marking path
    (pivot.goalClass H) k').trans (h.trans old.symm)

theorem retainedLabel_multiplicity (j : Fin p.labels.size) (other : j ≠ i) :
    (pivot.coefficients source H).labelMultiplicity (finCongr pivot.mutation.labels_size.symm j) =
      (hirzebruchPathCoefficients p k frame source H).labelMultiplicity j := by
  let q := pivot.mutation.shape
  let j' := finCongr pivot.mutation.labels_size.symm j
  have h := pivot.goalClass_pairing H (q.exceptional j')
  have he := pivot.mutation.auxiliaryPullback.otherExceptional_eq j other
  dsimp only at h
  rw [he] at h
  have old := congrFun (hirzebruchPathCoefficients_centers p frame source H) (.inr j)
  simp only [Sum.elim_inr, centerMultiplicity_label] at old
  exact (hirzebruchPathCoefficients_label q side.nextIndex pivot.sheared.marking
    (pivot.sourcePath source).val (pivot.goalClass H) j').trans (h.trans old.symm)

/-- The degree measured by a fiber is unchanged. -/
theorem fiberDegree_eq :
    (pivot.coefficients source H).sectionCoeff = (hirzebruchPathCoefficients p k frame source H).sectionCoeff := by
  let q := pivot.mutation.shape
  let F := (pivot.sourcePath source).val.pullback q.labels.size
    (pivot.sheared.fan.toricBoundary q.labels.size (pivot.sheared.marking.rays (hirzebruchFiberRay side.nextIndex)))
  have h := pivot.goalClass_pairing H F
  dsimp only [F] at h
  rw [pivot.fiber_eq source, (hirzebruchPathCoefficients_pairings p k frame source H).1] at h
  exact (hirzebruchPathCoefficients_pairings q side.nextIndex pivot.sheared.marking
    (pivot.sourcePath source).val (pivot.goalClass H)).1.symm.trans h

/-- The inverse-center multiplicity is the old fiber degree minus the selected multiplicity. -/
theorem inverseMultiplicity_eq :
    (pivot.coefficients source H).labelMultiplicity pivot.inverseCenter =
      (hirzebruchPathCoefficients p k frame source H).sectionCoeff -
        (hirzebruchPathCoefficients p k frame source H).labelMultiplicity i := by
  let q := pivot.mutation.shape
  have h := pivot.goalClass_pairing H (q.exceptional pivot.inverseCenter)
  dsimp only at h
  rw [pivot.inverseExceptional_eq source, map_sub, (hirzebruchPathCoefficients_pairings p k frame source H).1] at h
  have m := congrFun (hirzebruchPathCoefficients_centers p frame source H) (.inr i)
  simp only [Sum.elim_inr, centerMultiplicity_label] at m
  exact (hirzebruchPathCoefficients_label q side.nextIndex pivot.sheared.marking
    (pivot.sourcePath source).val (pivot.goalClass H) pivot.inverseCenter).trans
    (h.trans (congrArg (_ - ·) m.symm))

private theorem section_pairing (p : PresentationShape) (j : ℕ)
    {base' : Fan} (frame' : Fan.FrameChange (hirzebruchFan j) base')
    (path : Fan.StarPath base' p.fan) (x : p.LatticeCoordinates) (a : Fin 4) (ha : a = 0 ∨ a = 2) :
    let y := hirzebruchPathCoefficients p j frame' path x
    (p.fan.gram p.labels.size).toBilin' x
      (path.pullback p.labels.size (base'.toricBoundary p.labels.size (frame'.rays a))) =
      y.fiberCoeff - if a = 0 then (j : ℤ) * y.sectionCoeff else 0 := by
  rcases ha with rfl | rfl
  · change (p.fan.gram p.labels.size).toBilin' x
      (path.pullback p.labels.size (base'.toricBoundary p.labels.size (frame'.rays (hirzebruchSectionRay j)))) = _
    exact (hirzebruchPathCoefficients_pairings p j frame' path x).2
  · have ne : (2 : Fin 4) ≠ 0 := by decide
    simp only [ne, ite_false, sub_zero]
    exact hirzebruchPathCoefficients_positive_pairing p j frame' path x

/-- The new fiber coefficient loses the chosen multiplicity and gains one fiber
degree when the index increases. -/
theorem fiberCoefficient_eq :
    let y := hirzebruchPathCoefficients p k frame source H
    (pivot.coefficients source H).fiberCoeff =
      y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - y.labelMultiplicity i := by
  let old := p
  let new := pivot.mutation.shape
  let y := hirzebruchPathCoefficients p k frame source H
  let z := pivot.coefficients source H
  let a : Fin 4 := side.ray
  let Q := (pivot.sourcePath source).val.pullback new.labels.size
    (pivot.sheared.fan.toricBoundary new.labels.size (pivot.sheared.marking.rays a))
  have hh := pivot.goalClass_pairing H Q
  dsimp only [Q] at hh
  rw [pivot.section_eq source, map_sub] at hh
  have oldSection := section_pairing old k frame source (H) a side.ray_isSection
  have newSection := section_pairing new side.nextIndex pivot.sheared.marking (pivot.sourcePath source).val
    (pivot.goalClass H) a side.ray_isSection
  have m := congrFun (hirzebruchPathCoefficients_centers p frame source H) (.inr i)
  simp only [Sum.elim_inr, centerMultiplicity_label] at m
  change _ = y.fiberCoeff - (if a = 0 then (k : ℤ) * y.sectionCoeff else 0) at oldSection
  change _ = z.fiberCoeff - (if a = 0 then (side.nextIndex : ℤ) * z.sectionCoeff else 0) at newSection
  rw [oldSection, newSection, ← m] at hh
  change z.fiberCoeff - (if a = 0 then (side.nextIndex : ℤ) * z.sectionCoeff else 0) =
    y.fiberCoeff - (if a = 0 then (k : ℤ) * y.sectionCoeff else 0) - y.labelMultiplicity i at hh
  have hb : z.sectionCoeff = y.sectionCoeff := pivot.fiberDegree_eq source H
  rw [hb] at hh
  change z.fiberCoeff = y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - y.labelMultiplicity i
  cases side with
  | negative k =>
    simp only [a, HirzebruchSection.ray, HirzebruchSection.nextIndex, ite_true, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul] at hh
    simp only [HirzebruchSection.nextIndex, Nat.lt_succ_self, ite_true]
    omega
  | positive k =>
    have notZero : (2 : Fin 4) ≠ 0 := by decide
    simp only [a, HirzebruchSection.ray, notZero, ite_false, sub_zero] at hh
    simpa only [HirzebruchSection.nextIndex, Nat.not_succ_lt_self, ite_false, add_zero] using hh

/-- The change in total multiplicity is the fiber degree minus twice the
multiplicity at the selected center. -/
theorem totalMultiplicity_eq
    (squareOld : (p.fan.gram p.labels.size).toBilin' H H = 1)
    (canonicalOld : (p.fan.gram p.labels.size).toBilin' p.canonicalClass H = -3) :
    let y := hirzebruchPathCoefficients p k frame source H
    let z := pivot.coefficients source H
    z.totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * y.labelMultiplicity i := by
  let old := p
  let new := pivot.mutation.shape
  let x := H
  let y := hirzebruchPathCoefficients p k frame source H
  let z := pivot.coefficients source H
  have square : (new.fan.gram new.labels.size).toBilin' (pivot.goalClass H) (pivot.goalClass H) = 1 := by
    rw [pivot.goalClass_pairing H, pivot.goalClass_def, LinearEquiv.apply_symm_apply]
    exact squareOld
  have canonical : (new.fan.gram new.labels.size).toBilin' new.canonicalClass (pivot.goalClass H) = -3 := by
    have h := pivot.mutation.auxiliaryPullback.pairing new.canonicalClass (pivot.goalClass H)
    rw [pivot.mutation.auxiliaryPullback.canonicalClass_eq, pivot.goalClass_def, LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans (canonicalOld)
  have oldId := (hirzebruchPathCoefficients_identities old k frame source x
    (squareOld) (canonicalOld)).2
  have newId := (hirzebruchPathCoefficients_identities new side.nextIndex pivot.sheared.marking
    (pivot.sourcePath source).val (pivot.goalClass H) square canonical).2
  rw [← HirzebruchCoordinates.totalMultiplicity_def] at oldId newId
  change y.totalMultiplicity = 2 * y.fiberCoeff + (2 - k : ℤ) * y.sectionCoeff - 3 at oldId
  change z.totalMultiplicity = 2 * z.fiberCoeff + (2 - side.nextIndex : ℤ) * z.sectionCoeff - 3 at newId
  have hb : z.sectionCoeff = y.sectionCoeff := pivot.fiberDegree_eq source H
  have ha : z.fiberCoeff = y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) -
      y.labelMultiplicity i := pivot.fiberCoefficient_eq source H
  change z.totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * y.labelMultiplicity i
  rw [oldId, newId, ha, hb]
  cases side <;> simp [HirzebruchSection.nextIndex, Nat.cast_add] <;> ring

/-- At an interior pivot the continued section loses precisely the chosen
multiplicity, including when another center has the same value. -/
theorem sectionMultiplicities_eq :
    let q := pivot.mutation.shape
    let path := (pivot.sourcePath source).val
    let y := hirzebruchPathCoefficients p k frame source H
    let z := pivot.coefficients source H
    let J := Finset.univ.filter (OnBaseRay p source (frame.rays side.ray))
    let J' := Finset.univ.filter (OnBaseRay q path (pivot.sheared.marking.rays (side.ray : Fin 4)))
    J'.val.map (Sum.elim z.cornerMultiplicity z.labelMultiplicity) =
      (J.val.map (Sum.elim y.cornerMultiplicity y.labelMultiplicity)).erase (y.labelMultiplicity i) := by
  let q := pivot.mutation.shape
  let path := (pivot.sourcePath source).val
  let y := hirzebruchPathCoefficients p k frame source H
  let z := pivot.coefficients source H
  let U := frame.rays side.ray
  let V := pivot.sheared.marking.rays (side.ray : Fin 4)
  let J := Finset.univ.filter (OnBaseRay p source U)
  let J' := Finset.univ.filter (OnBaseRay q path V)
  let ec := finCongr (congrArg List.length (pivot.sourcePath source).property.symm)
  let el := finCongr pivot.mutation.labels_size.symm
  let e := ec.sumCongr el
  let C := Sum.elim y.cornerMultiplicity y.labelMultiplicity
  let C' := Sum.elim z.cornerMultiplicity z.labelMultiplicity
  have chosen : Sum.inr i ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply (onBaseRay_inr p source U i).mpr
    exact p.fan.ray_index_injective (pivot.charge_eq.trans (source.rayPosition_ray U).symm)
  have sets : J' = (J.erase (.inr i)).map e.toEmbedding := by
    apply Finset.ext
    intro c
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_erase]
    simp only [J, J', Finset.mem_filter, Finset.mem_univ, true_and]
    cases c with
    | inl j =>
      change OnBaseRay q path V (.inl (ec j)) ↔ _ ∧ OnBaseRay p source U (.inl j)
      have h := pivot.retainedCorner_incidence source (side.ray : Fin 4) j
      rw [onBaseRay_inl, onBaseRay_inl, h]
      simp [U]
    | inr j =>
      by_cases hj : j = i
      · subst j
        change OnBaseRay q path V (.inr pivot.inverseCenter) ↔ _ ∧ _
        simp only [ne_eq, not_true_eq_false, false_and]
        exact iff_false_intro (pivot.inverseLabel_offSection source)
      · change OnBaseRay q path V (.inr (el j)) ↔ _ ∧ OnBaseRay p source U (.inr j)
        rw [pivot.retainedLabel_onBaseRay source (side.ray : Fin 4) j hj]
        simp only [ne_eq, Sum.inr.injEq, hj, not_false_eq_true, true_and]
        rfl
  have vals : ∀ j ∈ (J.erase (.inr i)).val, C' (e j) = C j := by
    intro j h
    cases j with
    | inl j => exact pivot.retainedCorner_multiplicity source H j
    | inr j =>
      have other : j ≠ i :=
        fun eq => (Finset.mem_erase.mp (Finset.mem_def.mpr h)).1 (congrArg Sum.inr eq)
      exact pivot.retainedLabel_multiplicity source H j other
  change J'.val.map C' = (J.val.map C).erase (C (.inr i))
  rw [sets, Finset.map_val, Multiset.map_map]
  exact (Multiset.map_congr rfl vals).trans (by
    rw [Finset.erase_val]
    exact Multiset.map_erase_of_mem _ _ (Finset.mem_def.mp chosen))

/-- The old corner order and old label slots give the exact transported index. -/
def retainedCenterIndex :
    (Fin source.edges.length ⊕ Fin p.labels.size) ≃
      (Fin (pivot.sourcePath source).val.edges.length ⊕ Fin pivot.mutation.shape.labels.size) :=
  (finCongr (congrArg List.length (pivot.sourcePath source).property.symm)).sumCongr
    (finCongr pivot.mutation.labels_size.symm)

theorem retainedCenterData
    (u : Fin 4) (c : Fin source.edges.length ⊕ Fin p.labels.size)
    (proper : IsProperCenter p source c)
    (hit : OnBaseRay p source (frame.rays u) c)
    (other : c ≠ .inr i) :
    let q := pivot.mutation.shape
    let path := (pivot.sourcePath source).val
    let c' := pivot.retainedCenterIndex source c
    IsProperCenter q path c' ∧ OnBaseRay q path (pivot.sheared.marking.rays u) c' ∧
      centerMultiplicity q path (pivot.goalClass H) c' = centerMultiplicity p source (H) c := by
  let q := pivot.mutation.shape
  let path := (pivot.sourcePath source).val
  have before := hirzebruchPathCoefficients_centers p frame source (H)
  have after := hirzebruchPathCoefficients_centers q pivot.sheared.marking path (pivot.goalClass H)
  cases c with
  | inl j =>
    let j' := finCongr (congrArg List.length (pivot.sourcePath source).property.symm) j
    have newHit : OnBaseRay q path (pivot.sheared.marking.rays u) (.inl j') := by
      rw [onBaseRay_inl, pivot.retainedCorner_incidence source u j]
      exact (onBaseRay_inl p source (frame.rays u) j).mp hit
    have same := pivot.retainedCorner_multiplicity source H j
    exact ⟨pivot.retainedCorner_proper source j proper, newHit,
      (congrFun after (.inl j')).symm.trans (same.trans (congrFun before (.inl j)))⟩
  | inr j =>
    have distinct : j ≠ i := fun eq => other (congrArg Sum.inr eq)
    let j' := finCongr pivot.mutation.labels_size.symm j
    have newHit := (pivot.retainedLabel_onBaseRay source u j distinct).2 hit
    have same := pivot.retainedLabel_multiplicity source H j distinct
    exact ⟨newHit.label_proper, newHit,
      (congrFun after (.inr j')).symm.trans (same.trans (congrFun before (.inr j)))⟩

/-- Execute the interior mutation and transport its ruled basis to the resulting presentation. -/
def replay {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k) {side : HirzebruchSection k}
    {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape side s.frame i) :
    RuledPreparation input side.nextIndex :=
  let out := s.synchronized.mutateSource pivot.mutation_eq
  let shape : out.source.action.val.target.shape = pivot.mutation.shape := out.source.shape
  let path := ((pivot.sourcePath s.source).val.toEndpoint (congrArg PresentationShape.fan shape).symm).val
  ⟨out, pivot.sheared.fan, pivot.sheared.marking, path, s.target⟩

/-- The replayed degrees and total multiplicity are those computed by the mutation. -/
theorem replay_coefficients {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k) {side : HirzebruchSection k}
    {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape side s.frame i)
    (marking : input.HasIdentityMarking) :
    let a := (pivot.replay s).coefficients marking
    let b := pivot.coefficients s.source (s.synchronized.goalClass marking s.target)
    (a.sectionCoeff, a.fiberCoeff, a.totalMultiplicity) = (b.sectionCoeff, b.fiberCoeff, b.totalMultiplicity) := by
  let out := pivot.replay s
  let new := out.synchronized.goalClass marking out.target
  let frame := pivot.sheared.marking
  let path := (pivot.sourcePath s.source).val
  let shape : out.synchronized.source.action.val.target.shape = pivot.mutation.shape := out.synchronized.source.shape
  let fields {c d : ℕ} (u : HirzebruchCoordinates c d) : ℤ × ℤ × ℤ :=
    (u.sectionCoeff, u.fiberCoeff, u.totalMultiplicity)
  have moved := s.synchronized.goalClass_mutateSource marking pivot.mutation_eq s.target
  dsimp only
  rw [RuledPreparation.coefficients_def]
  exact (hirzebruchPathCoefficients_toEndpoint shape frame path new).trans
    (congrArg (fields ∘ hirzebruchPathCoefficients pivot.mutation.shape side.nextIndex frame path) moved)

/-- On the continued positive section, the replay erases the selected label's multiplicity. -/
theorem replay_positiveSection {input : StructuralInput} {k : ℕ} (s : RuledPreparation input (k + 1))
    {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape (.positive k) s.frame i)
    (marking : input.HasIdentityMarking) :
    (pivot.replay s).positiveSectionMultiplicities marking =
      (s.positiveSectionMultiplicities marking).erase
        (centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) (.inr i)) := by
  let out := pivot.replay s
  let p := s.synchronized.source.action.val.target.shape
  let q := pivot.mutation.shape
  let H := s.synchronized.goalClass marking s.target
  let new := out.synchronized.goalClass marking out.target
  let path := (pivot.sourcePath s.source).val
  let v := pivot.sheared.marking.rays (hirzebruchPositiveSectionRay k)
  let shape : out.synchronized.source.action.val.target.shape = q := out.synchronized.source.shape
  have moved := s.synchronized.goalClass_mutateSource marking pivot.mutation_eq s.target
  change (shape ▸ new : q.LatticeCoordinates) = pivot.goalClass H at moved
  have same := centerMultiplicitiesOnRay_toEndpoint shape path new v
  rw [moved] at same
  rw [RuledPreparation.positiveSectionMultiplicities_def, RuledPreparation.positiveSectionMultiplicities_def]
  refine same.trans ?_
  have updated := pivot.sectionMultiplicities_eq s.source H
  have old := hirzebruchPathCoefficients_centers p s.frame s.source H
  have next := hirzebruchPathCoefficients_centers q pivot.sheared.marking path (pivot.goalClass H)
  have selected := congrFun old (.inr i)
  dsimp only [Sum.elim_inr] at selected
  dsimp only at updated
  rw [show Sum.elim (pivot.coefficients s.source H).cornerMultiplicity
      (pivot.coefficients s.source H).labelMultiplicity = _ from next,
    old, selected] at updated
  exact updated

/-- Carry an old center into the path of the actual replayed mutation. -/
def replayRetainedCenterIndex {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)
    {side : HirzebruchSection k} {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape side s.frame i)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size) :
    let out := pivot.replay s
    Fin out.source.edges.length ⊕ Fin out.synchronized.source.action.val.target.shape.labels.size :=
  let out := pivot.replay s
  centerIndexToEndpoint out.synchronized.source.shape (pivot.sourcePath s.source).val
    (pivot.retainedCenterIndex s.source c)

/-- Every distinct retained center keeps its proximity, marked incidence, and exact multiplicity after replay. -/
theorem replay_retainedCenterData {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)
    {side : HirzebruchSection k} {i : Fin s.synchronized.source.action.val.target.shape.labels.size}
    (pivot : RuledInteriorMutation s.synchronized.source.action.val.target.shape side s.frame i)
    (marked : input.HasIdentityMarking) (u : Fin 4)
    (c : Fin s.source.edges.length ⊕ Fin s.synchronized.source.action.val.target.shape.labels.size)
    (proper : IsProperCenter _ s.source c) (hit : OnBaseRay _ s.source (s.frame.rays u) c) (distinct : c ≠ .inr i) :
    let out := pivot.replay s
    let d := pivot.replayRetainedCenterIndex s c
    IsProperCenter _ out.source d ∧ OnBaseRay _ out.source (out.frame.rays u) d ∧
      centerMultiplicity _ out.source (out.synchronized.goalClass marked out.target) d =
        centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c := by
  let out := pivot.replay s
  let q := pivot.mutation.shape
  let path := (pivot.sourcePath s.source).val
  let H := s.synchronized.goalClass marked s.target
  let new := out.synchronized.goalClass marked out.target
  let shape : out.synchronized.source.action.val.target.shape = q := out.synchronized.source.shape
  have data := centerData_toEndpoint shape path new (pivot.sheared.marking.rays u)
    (pivot.retainedCenterIndex s.source c)
  have old := pivot.retainedCenterData s.source H u c proper hit distinct
  refine ⟨data.1.mpr old.1, data.2.1.mpr old.2.1, data.2.2.trans ?_⟩
  have moved := s.synchronized.goalClass_mutateSource marked pivot.mutation_eq s.target
  change (shape ▸ new : q.LatticeCoordinates) = pivot.goalClass H at moved
  rw [moved]
  exact old.2.2

end RuledInteriorMutation

/-- Replay a proper interior pivot and compute the three updated coefficients. -/
@[expose] def RuledPreparation.pivotAtInterior {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)
    (side : HirzebruchSection k) (marking : input.HasIdentityMarking)
    (i : Fin s.synchronized.source.action.val.target.shape.labels.size)
    (hit : OnBaseRay _ s.source (s.frame.rays side.ray) (.inr i)) : let y := s.coefficients marking
    let m := centerMultiplicity _ s.source (s.synchronized.goalClass marking s.target) (.inr i)
    { next : RuledPreparation input side.nextIndex //
      (next.coefficients marking).sectionCoeff = y.sectionCoeff ∧
        (next.coefficients marking).fiberCoeff =
          y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - m ∧
        (next.coefficients marking).totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * m } := by
  let w := s.synchronized
  let p := w.source.action.val.target.shape
  let H := w.goalClass marking s.target
  let y := s.coefficients marking
  let pivot := RuledInteriorMutation.compute p side s.frame s.source i hit.charge_eq
  let next := pivot.replay s
  let z := pivot.coefficients s.source H
  have same := pivot.replay_coefficients s marking
  have degree : z.sectionCoeff = y.sectionCoeff := by
    simpa only [y, RuledPreparation.coefficients_def] using pivot.fiberDegree_eq s.source H
  have square := w.goalClass_square marking s.target
  have canonical := w.canonicalClass_pair_goalClass marking s.target
  have total : z.totalMultiplicity = y.totalMultiplicity + y.sectionCoeff - 2 * y.labelMultiplicity i := by
    simpa only [y, RuledPreparation.coefficients_def] using pivot.totalMultiplicity_eq s.source H square canonical
  have selected : y.labelMultiplicity i = centerMultiplicity p s.source H (.inr i) := by
    dsimp only [y]
    rw [RuledPreparation.coefficients_def]
    exact congrFun (hirzebruchPathCoefficients_centers p s.frame s.source H) (.inr i)
  refine ⟨next, (congrArg Prod.fst same).trans degree, ?_, ?_⟩
  · have eq : (next.coefficients marking).fiberCoeff =
        y.fiberCoeff + (if k < side.nextIndex then y.sectionCoeff else 0) - y.labelMultiplicity i := by
      simpa only [y, RuledPreparation.coefficients_def] using
        (congrArg (fun v => v.2.1) same).trans (pivot.fiberCoefficient_eq s.source H)
    exact eq.trans (congrArg (_ - ·) selected)
  · have eq := (congrArg (fun v => v.2.2) same).trans total
    rwa [selected] at eq

end ClusterFactorization.Descent
