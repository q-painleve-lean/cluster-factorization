/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Descent.Ruled.Basic

/-! # Synchronized ruled states and their transported center indices -/

public section

namespace ClusterFactorization.Descent

/-- Actual ruled and plane refinements of a general synchronized pair. -/
structure RuledPreparation (input : StructuralInput) (k : ℕ) where
  synchronized : Boundary.AlignedSynchronization input
  base : Fan
  frame : Fan.FrameChange (hirzebruchFan k) base
  source : Fan.StarPath base synchronized.source.action.val.target.shape.fan
  target : Fan.StarPath planeFan synchronized.target.action.val.target.shape.fan

namespace RuledPreparation

variable {input : StructuralInput} {k : ℕ} (s : RuledPreparation input k)

/-- The target plane line in the marked ruled basis of the source. -/
def coefficients (marked : input.HasIdentityMarking) :
    HirzebruchCoordinates s.source.edges.length s.synchronized.source.action.val.target.shape.labels.size :=
  hirzebruchPathCoefficients _ k s.frame s.source (s.synchronized.goalClass marked s.target)

/-- The multiset of multiplicities directly incident to the marked positive section. -/
def positiveSectionMultiplicities (marked : input.HasIdentityMarking) : Multiset ℤ :=
  centerMultiplicitiesOnRay _ s.source (s.synchronized.goalClass marked s.target)
    (s.frame.rays (hirzebruchPositiveSectionRay k))

theorem coefficients_def (marked : input.HasIdentityMarking) :
    s.coefficients marked =
      hirzebruchPathCoefficients _ k s.frame s.source (s.synchronized.goalClass marked s.target) := by rfl

theorem coefficients_sectionCoeff (marked : input.HasIdentityMarking) :
    let p := s.synchronized.source.action.val.target.shape
    let x := s.synchronized.goalClass marked s.target
    (s.coefficients marked).sectionCoeff = (p.fan.gram p.labels.size).toBilin' x
      (s.source.pullback p.labels.size (s.base.toricBoundary p.labels.size (s.frame.rays (hirzebruchFiberRay k)))) :=
  (hirzebruchPathCoefficients_pairings _ k s.frame s.source
    (s.synchronized.goalClass marked s.target)).1.symm

theorem coefficients_fiberCoeff (marked : input.HasIdentityMarking) :
    let p := s.synchronized.source.action.val.target.shape
    let x := s.synchronized.goalClass marked s.target
    (s.coefficients marked).fiberCoeff = (p.fan.gram p.labels.size).toBilin' x
      (s.source.pullback p.labels.size
        (s.base.toricBoundary p.labels.size (s.frame.rays (hirzebruchPositiveSectionRay k)))) :=
  (hirzebruchPathCoefficients_positive_pairing _ k s.frame s.source
    (s.synchronized.goalClass marked s.target)).symm

theorem positiveSectionMultiplicities_def (marked : input.HasIdentityMarking) :
    s.positiveSectionMultiplicities marked =
      centerMultiplicitiesOnRay _ s.source (s.synchronized.goalClass marked s.target)
        (s.frame.rays (hirzebruchPositiveSectionRay k)) := by rfl

theorem mem_positiveSectionMultiplicities (marked : input.HasIdentityMarking) (m : ℤ) :
    m ∈ s.positiveSectionMultiplicities marked ↔
      ∃ c, OnBaseRay _ s.source (s.frame.rays (hirzebruchPositiveSectionRay k)) c ∧
        centerMultiplicity _ s.source (s.synchronized.goalClass marked s.target) c = m :=
  mem_centerMultiplicitiesOnRay _ _ _ _ _

theorem coefficients_bounds (marked : input.HasIdentityMarking) (valid : input.Admissible) :
    0 < (s.coefficients marked).sectionCoeff ∧ k * (s.coefficients marked).sectionCoeff ≤ (s.coefficients marked).fiberCoeff :=
  s.synchronized.goalClass_ruled_bounds marked valid k s.frame s.source s.target

end RuledPreparation

/-- Compute the total of all center multiplicities on the actual presentation. -/
def RuledRefinement.totalMultiplicity {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) : ℤ :=
  let L := (p.fan.gram p.labels.size).toBilin' x
  (∑ j : Fin next.view.path.edges.length, L (next.view.frame.coordinates p.labels.size
    (next.view.path.cornerExceptional p.labels.size j))) +
    ∑ i : Fin p.labels.size, L (p.exceptional i)

theorem RuledRefinement.totalMultiplicity_def {k : ℕ} {p : PresentationShape}
    (next : RuledRefinement k p.fan) (x : p.LatticeCoordinates) :
    let L := (p.fan.gram p.labels.size).toBilin' x
    next.totalMultiplicity x =
      (∑ j : Fin next.view.path.edges.length, L (next.view.frame.coordinates p.labels.size
        (next.view.path.cornerExceptional p.labels.size j))) +
        ∑ i : Fin p.labels.size, L (p.exceptional i) := by rfl

/-- The normalized degrees and total multiplicity read the same classes on the original presentation. -/
theorem RuledRefinement.coefficients_inFrame {k : ℕ} {p : PresentationShape}
    (refinement : RuledRefinement k p.fan) (H : p.LatticeCoordinates) :
    let e := refinement.view.frame
    let q := p.inFrame e
    let path := refinement.view.path
    let y := hirzebruchPathCoefficients q k refinement.marking path ((p.inFramePullback e).symm H)
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (e.coordinates p.labels.size (path.pullback p.labels.size
        (refinement.base.toricBoundary p.labels.size (refinement.marking.rays j))))
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), refinement.totalMultiplicity H) := by
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let A := p.inFramePullback e
  let H' := A.symm H
  have pair (j : Fin (hirzebruchFan k).rays.size) :
      let x (r : ℕ) :=
        refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
      (q.fan.gram q.labels.size).toBilin' (A.symm H) (x _) =
        (p.fan.gram p.labels.size).toBilin' H (e.coordinates p.labels.size (x _)) := by
    let x (r : ℕ) :=
      refinement.view.path.pullback r (refinement.base.toricBoundary r (refinement.marking.rays j))
    have h := (p.inFramePullback_pairing e (A.symm H) (x q.labels.size)).symm
    change _ = (p.fan.gram p.labels.size).toBilin' (A (A.symm H)) (A (x q.labels.size)) at h
    rw [A.apply_symm_apply] at h
    exact h.trans (congrArg ((p.fan.gram p.labels.size).toBilin' H) (p.inFramePullback_family e x))
  have b := (hirzebruchPathCoefficients_pairings q k refinement.marking refinement.view.path (A.symm H)).1
  have a := hirzebruchPathCoefficients_positive_pairing q k refinement.marking refinement.view.path (A.symm H)
  dsimp only
  apply Prod.ext (b.symm.trans (pair _))
  apply Prod.ext (a.symm.trans (pair _))
  let B := (p.fan.gram p.labels.size).toBilin' H
  let M := Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
    (fun j => B (Pi.single (.inr j) 1))
  let indices := inFrameCenterIndex p e path
  change (hirzebruchPathCoefficients q k refinement.marking path H').totalMultiplicity = _
  rw [HirzebruchCoordinates.totalMultiplicity_def]
  rw [hirzebruchPathCoefficients_centers q refinement.marking path H']
  have eq (c : Fin path.edges.length ⊕ Fin q.labels.size) :
      centerMultiplicity q path H' c = M (indices c) :=
    centerMultiplicity_inFrame p e path H c
  calc
    _ = ∑ c, M (indices c) := Finset.sum_congr rfl (fun c _ => eq c)
    _ = ∑ c, M c := Equiv.sum_comp indices M
    _ = refinement.totalMultiplicity H := by
      rw [RuledRefinement.totalMultiplicity_def]
      exact Fintype.sum_sum_type M

/-- Transport degrees and total multiplicity along a presentation equality. -/
theorem hirzebruchPathCoefficients_toEndpoint {a b : PresentationShape} (same : a = b)
    {k : ℕ} {base : Fan} (frame : Fan.FrameChange (hirzebruchFan k) base)
    (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) :
    let u := hirzebruchPathCoefficients a k frame (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x
    let v := hirzebruchPathCoefficients b k frame path (same ▸ x)
    (u.sectionCoeff, u.fiberCoeff, u.totalMultiplicity) = (v.sectionCoeff, v.fiberCoeff, v.totalMultiplicity) := by
  subst b
  rfl

/-- Replay the source frame changes of a ruled refinement. -/
def normalizeRuled {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) : RuledPreparation input k :=
  let out := sync.inSourceFrame r.view.frame
  let path := (r.view.path.toEndpoint out.property.1.symm).val
  ⟨out.val, r.base, r.marking, path, sync.inSourceFrame_targetPath r.view.frame target⟩

/-- Read the degrees and total multiplicity after replaying the source frame changes. -/
theorem normalizeRuled_coefficients {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan) (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let out := normalizeRuled sync r target
    let p := sync.source.action.val.target.shape
    let H := sync.goalClass marking target
    let L := (p.fan.gram p.labels.size).toBilin' H
    let R (j : Fin (hirzebruchFan k).rays.size) :=
      L (r.view.frame.coordinates p.labels.size (r.view.path.pullback p.labels.size
        (r.base.toricBoundary p.labels.size (r.marking.rays j))))
    let y := out.coefficients marking
    (y.sectionCoeff, y.fiberCoeff, y.totalMultiplicity) =
      (R (hirzebruchFiberRay k), R (hirzebruchPositiveSectionRay k), r.totalMultiplicity H) := by
  let out := normalizeRuled sync r target
  let source_eq := sync.inSourceFrame_source_shape r.view.frame
  let H := out.synchronized.goalClass marking out.target
  have goal := sync.goalClass_inSourceFrame marking r.view.frame target
  change (source_eq ▸ H : (sync.source.action.val.target.shape.inFrame r.view.frame).LatticeCoordinates) =
    (sync.source.action.val.target.shape.inFramePullback r.view.frame).symm (sync.goalClass marking target) at goal
  have between := hirzebruchPathCoefficients_toEndpoint source_eq r.marking r.view.path H
  dsimp only at between
  rw [goal] at between
  exact between.trans (r.coefficients_inFrame (sync.goalClass marking target))

/-- Transport the multiplicity multiset on a base ray along a presentation equality. -/
theorem centerMultiplicitiesOnRay_toEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) (u : Fin base.rays.size) :
    centerMultiplicitiesOnRay a (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x u =
      centerMultiplicitiesOnRay b path (same ▸ x) u := by
  subst b
  rfl

open Classical in
/-- Read the continued section in the actual fan before normalizing its frame. -/
theorem RuledRefinement.sectionMultiplicities_inFrame {p : PresentationShape} {k : ℕ}
    (refinement : RuledRefinement k p.fan) (H : p.LatticeCoordinates) :
    let e := refinement.view.frame
    let path := refinement.view.path
    let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
    let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) :=
      Sum.elim (fun j => path.rayIncidence v j ≠ 0)
        (fun j => p.labels[j] = e.rays (path.rayPosition v)) c
    let B := (p.fan.gram p.labels.size).toBilin' H
    let M := Sum.elim (fun j => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size j)))
      (fun j => B (Pi.single (.inr j) 1))
    centerMultiplicitiesOnRay (p.inFrame e) path ((p.inFramePullback e).symm H) v =
      (Finset.univ.filter Q).val.map M := by
  dsimp only
  let e := refinement.view.frame
  let q := p.inFrame e
  let path : Fan.StarPath refinement.base q.fan := refinement.view.path
  let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
  let A := p.inFramePullback e
  let B := (p.fan.gram p.labels.size).toBilin' H
  let labelIndex := finCongr (p.inFrame_labelCount e)
  let E := (Equiv.refl (Fin path.edges.length)).sumCongr labelIndex
  let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) :=
    Sum.elim (fun j => path.rayIncidence v j ≠ 0)
      (fun j => p.labels[j] = e.rays (path.rayPosition v)) c
  let M := Sum.elim (fun j => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size j)))
    (fun j => B (Pi.single (.inr j) 1))
  let P := OnBaseRay q path v
  let J := Finset.univ.filter P
  have mapped : J.map E.toEmbedding = Finset.univ.filter Q := by
    change (Finset.univ.filter P).map E.toEmbedding = _
    rw [Finset.map_filter, Finset.map_univ_equiv]
    apply Finset.filter_congr
    intro c _
    obtain ⟨c, rfl⟩ := E.surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact onBaseRay_inFrame p e refinement.view.path v c
  change centerMultiplicitiesOnRay q path (A.symm H) v = (Finset.univ.filter Q).val.map M
  unfold centerMultiplicitiesOnRay
  change J.val.map (centerMultiplicity q path (A.symm H)) = _
  rw [← mapped, Finset.map_val E.toEmbedding J, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c _
  exact centerMultiplicity_inFrame p e refinement.view.path H c

open Classical in
theorem normalizeRuled_sectionMultiplicities {input : StructuralInput} {k : ℕ}
    (sync : Boundary.AlignedSynchronization input)
    (refinement : RuledRefinement k sync.source.action.val.target.shape.fan) (marking : input.HasIdentityMarking)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    let e := refinement.view.frame
    let path := refinement.view.path
    let v := refinement.marking.rays (hirzebruchPositiveSectionRay k)
    let Q (c : Fin path.edges.length ⊕ Fin p.labels.size) :=
      Sum.elim (fun j => path.rayIncidence v j ≠ 0)
        (fun j => p.labels[j] = e.rays (path.rayPosition v)) c
    let B := (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target)
    let M := Sum.elim (fun j => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size j)))
      (fun j => B (Pi.single (.inr j) 1))
    (normalizeRuled sync refinement target).positiveSectionMultiplicities marking = (Finset.univ.filter Q).val.map M := by
  let out := normalizeRuled sync refinement target
  let shape := sync.inSourceFrame_source_shape refinement.view.frame
  let H := out.synchronized.goalClass marking out.target
  have moved := sync.goalClass_inSourceFrame marking refinement.view.frame target
  change (shape ▸ H : (sync.source.action.val.target.shape.inFrame refinement.view.frame).LatticeCoordinates) =
    (sync.source.action.val.target.shape.inFramePullback refinement.view.frame).symm (sync.goalClass marking target) at moved
  have same := centerMultiplicitiesOnRay_toEndpoint shape refinement.view.path H
    (refinement.marking.rays (hirzebruchPositiveSectionRay k))
  rw [moved] at same
  exact same.trans (refinement.sectionMultiplicities_inFrame (sync.goalClass marking target))

/-- Centers keep their indices when a path's endpoint is transported along a presentation equality. -/
def centerIndexToEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) :
    let actual := (path.toEndpoint (congrArg PresentationShape.fan same).symm).val
    (Fin actual.edges.length ⊕ Fin a.labels.size) ≃ (Fin path.edges.length ⊕ Fin b.labels.size) :=
  (finCongr (congrArg List.length (path.toEndpoint (congrArg PresentationShape.fan same).symm).property)).sumCongr
    (finCongr (congrArg (fun p : PresentationShape => p.labels.size) same))

/-- The transported center has the same proximity, incidence, and multiplicity. -/
theorem centerData_toEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) (u : Fin base.rays.size)
    (c : Fin path.edges.length ⊕ Fin b.labels.size) :
    let actual := (path.toEndpoint (congrArg PresentationShape.fan same).symm).val
    let d := (centerIndexToEndpoint same path).symm c
    (IsProperCenter a actual d ↔ IsProperCenter b path c) ∧
      (OnBaseRay a actual u d ↔ OnBaseRay b path u c) ∧
      centerMultiplicity a actual x d = centerMultiplicity b path (same ▸ x) c := by
  subst b
  have index : (centerIndexToEndpoint (rfl : a = a) path).symm c = c := by
    cases c <;> rfl
  dsimp only
  rw [index]
  exact ⟨Iff.rfl, Iff.rfl, rfl⟩

/-- Identify a center in the reframed basis with the center in the actual replayed presentation. -/
def normalizeRuled_centerIndex {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) :
    let p := sync.source.action.val.target.shape
    let out := normalizeRuled sync r target
    (Fin r.view.path.edges.length ⊕ Fin p.labels.size) ≃
      (Fin out.source.edges.length ⊕ Fin out.synchronized.source.action.val.target.shape.labels.size) :=
  let p := sync.source.action.val.target.shape
  (inFrameCenterIndex p r.view.frame r.view.path).symm.trans
    (centerIndexToEndpoint (sync.inSourceFrame_source_shape r.view.frame) r.view.path).symm

/-- Normalization transports the specified proper center with its marked ray and multiplicity. -/
theorem normalizeRuled_centerData {input : StructuralInput} {k : ℕ} (sync : Boundary.AlignedSynchronization input)
    (r : RuledRefinement k sync.source.action.val.target.shape.fan)
    (target : Fan.StarPath planeFan sync.target.action.val.target.shape.fan) (marking : input.HasIdentityMarking) (u : Fin 4)
    (c : Fin r.view.path.edges.length ⊕ Fin sync.source.action.val.target.shape.labels.size)
    (proper : Sum.elim (fun i => ∀ j, r.view.path.cornerIncidence j i = 0) (fun _ => True) c)
    (incident : let p := sync.source.action.val.target.shape
      let ray := r.marking.rays u
      Sum.elim (fun j => r.view.path.rayIncidence ray j ≠ 0)
        (fun j => p.labels[j] = r.view.frame.rays (r.view.path.rayPosition ray)) c) :
    let p := sync.source.action.val.target.shape
    let e := r.view.frame
    let path := r.view.path
    let out := normalizeRuled sync r target
    let d := normalizeRuled_centerIndex sync r target c
    let q := out.synchronized.source.action.val.target.shape
    let B := (p.fan.gram p.labels.size).toBilin' (sync.goalClass marking target)
    IsProperCenter q out.source d ∧ OnBaseRay q out.source (out.frame.rays u) d ∧
      centerMultiplicity q out.source (out.synchronized.goalClass marking out.target) d =
        Sum.elim (fun i => B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
          (fun j => B (p.exceptional j)) c := by
  let p := sync.source.action.val.target.shape
  let e := r.view.frame
  let path := r.view.path
  let out := normalizeRuled sync r target
  let shape := sync.inSourceFrame_source_shape e
  let H := out.synchronized.goalClass marking out.target
  let E := inFrameCenterIndex p e path
  let z := E.symm c
  have origin : E z = c := E.apply_symm_apply c
  have hit : OnBaseRay (p.inFrame e) path (r.marking.rays u) z := by
    refine (onBaseRay_inFrame p e path (r.marking.rays u) z).2 ?_
    change Sum.elim _ _ (E z)
    rwa [origin]
  have good : IsProperCenter (p.inFrame e) path z := by
    have h : Sum.elim (fun i => ∀ j, path.cornerIncidence j i = 0) (fun _ => True) (E z) := by
      rwa [origin]
    cases sum : z with
    | inl i =>
      rw [sum] at h
      simp only [E, inFrameCenterIndex_corner, Sum.elim_inl] at h
      exact (isProperCenter_inl (p.inFrame e) path i).mpr h
    | inr j =>
      rw [sum] at hit
      exact hit.label_proper
  have data := centerData_toEndpoint shape path H (r.marking.rays u) z
  refine ⟨data.1.mpr good, data.2.1.mpr hit, data.2.2.trans ?_⟩
  have moved := sync.goalClass_inSourceFrame marking e target
  change (shape ▸ H : (p.inFrame e).LatticeCoordinates) = (p.inFramePullback e).symm (sync.goalClass marking target) at moved
  rw [moved]
  have eq := centerMultiplicity_inFrame p e path (sync.goalClass marking target) z
  change _ = Sum.elim _ _ (E z) at eq
  rwa [origin] at eq

end ClusterFactorization.Descent
