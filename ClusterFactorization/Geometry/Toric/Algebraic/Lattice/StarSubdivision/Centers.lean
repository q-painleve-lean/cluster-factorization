/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

import ClusterFactorization.Logic.Equiv.Sum

/-! # Centers, multiplicities and proximity along a fan refinement -/

public section

namespace ClusterFactorization

/-- A corner is proper if neither incident ray was introduced by a previous
corner. An interior label is proper if it lies on a ray of the base fan. -/
def IsProperCenter (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan) :
    (Fin path.edges.length ⊕ Fin p.labels.size) → Prop
  | .inl j => ∀ i, path.cornerIncidence i j = 0
  | .inr k => ∀ i, p.labels[k] ≠ path.cornerPosition i

@[simp] theorem isProperCenter_inl (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (j : Fin path.edges.length) :
    IsProperCenter p path (.inl j) ↔ ∀ i, path.cornerIncidence i j = 0 := Iff.rfl

@[simp] theorem isProperCenter_inr (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (k : Fin p.labels.size) :
    IsProperCenter p path (.inr k) ↔ ∀ i, p.labels[k] ≠ path.cornerPosition i := Iff.rfl

instance (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan) :
    DecidablePred (IsProperCenter p path) := fun e => by
  cases e <;> simp only [isProperCenter_inl, isProperCenter_inr] <;> infer_instance

/-- Whether a center is incident to the strict transform of a base ray. -/
def OnBaseRay (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (ray : Fin base.rays.size) : (Fin path.edges.length ⊕ Fin p.labels.size) → Prop
  | .inl c => path.rayIncidence ray c ≠ 0
  | .inr i => p.labels[i] = path.rayPosition ray

@[simp] theorem onBaseRay_inl (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (ray : Fin base.rays.size) (c : Fin path.edges.length) :
    OnBaseRay p path ray (.inl c) ↔ path.rayIncidence ray c ≠ 0 := Iff.rfl

@[simp] theorem onBaseRay_inr (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (ray : Fin base.rays.size) (i : Fin p.labels.size) :
    OnBaseRay p path ray (.inr i) ↔ p.labels[i] = path.rayPosition ray := Iff.rfl

instance (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan) (ray : Fin base.rays.size) :
    DecidablePred (OnBaseRay p path ray) := fun c => by
  cases c <;> simp only [onBaseRay_inl, onBaseRay_inr] <;> infer_instance

theorem OnBaseRay.charge_eq {p : PresentationShape} {base : Fan} {path : Fan.StarPath base p.fan}
    {ray : Fin base.rays.size} {i : Fin p.labels.size} (h : OnBaseRay p path ray (.inr i)) :
    p.charge i = base.rays[ray] :=
  (congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j])
    ((onBaseRay_inr p path ray i).mp h)).trans (path.rayPosition_ray ray)

/-- Find the base ray carrying a proper label by finite search. -/
def properLabelBaseRay (p : PresentationShape) {base : Fan} (path : Fan.StarPath base p.fan)
    (i : Fin p.labels.size) (proper : IsProperCenter p path (.inr i)) :
    { u : Fin base.rays.size // OnBaseRay p path u (.inr i) } := by
  let test (u : Fin base.rays.size) := decide (OnBaseRay p path u (.inr i))
  have existsHit : ∃ u, test u = true := by
    rcases path.rayPosition_or_cornerPosition p.labels[i] with ⟨u, h⟩ | ⟨j, h⟩
    · exact ⟨u, decide_eq_true ((onBaseRay_inr p path u i).mpr h.symm)⟩
    · exact (((isProperCenter_inr p path i).mp proper) j h.symm).elim
  cases found : (List.finRange base.rays.size).find? test with
  | none =>
    exfalso
    obtain ⟨u, h⟩ := existsHit
    exact (List.find?_eq_none.mp found u (List.mem_finRange u)) h
  | some u =>
    exact ⟨u, of_decide_eq_true (show test u = true from List.find?_some found)⟩

theorem OnBaseRay.label_proper {p : PresentationShape} {base : Fan} {path : Fan.StarPath base p.fan}
    {u : Fin base.rays.size} {i : Fin p.labels.size} (h : OnBaseRay p path u (.inr i)) :
    IsProperCenter p path (.inr i) := by
  apply (isProperCenter_inr p path i).mpr
  intro j hj
  exact path.cornerPosition_ne_rayPosition j u (hj.symm.trans ((onBaseRay_inr p path u i).mp h))

/-- Retain one copy of the multiplicity of each center on the given ray. -/
@[expose] def centerMultiplicitiesOnRay (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (u : Fin f.rays.size) : Multiset ℤ :=
  (Finset.univ.filter (OnBaseRay p path u)).val.map (centerMultiplicity p path x)

/-- Membership is witnessed by an incident center of the specified multiplicity. -/
theorem mem_centerMultiplicitiesOnRay (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (u : Fin f.rays.size) (m : ℤ) :
    m ∈ centerMultiplicitiesOnRay p path x u ↔
      ∃ c, OnBaseRay p path u c ∧ centerMultiplicity p path x c = m := by
  simp only [centerMultiplicitiesOnRay, Multiset.mem_map, ← Finset.mem_def, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem centerMultiplicitiesOnRay_eq_zero_iff (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (u : Fin f.rays.size) :
    centerMultiplicitiesOnRay p path x u = 0 ↔ ∀ c, ¬ OnBaseRay p path u c := by
  unfold centerMultiplicitiesOnRay
  rw [Multiset.map_eq_zero]
  constructor
  · intro h c hc
    have hm : c ∈ (Finset.univ.filter (OnBaseRay p path u)).val :=
      Finset.mem_def.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [h] at hm
    exact Multiset.notMem_zero _ hm
  · intro empty
    have h : Finset.univ.filter (OnBaseRay p path u) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun c hc => empty c (Finset.mem_filter.mp hc).2)
    rw [h]
    rfl

/-- Transport the multiplicity multiset on a base ray along a presentation equality. -/
theorem centerMultiplicitiesOnRay_toEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) (u : Fin base.rays.size) :
    centerMultiplicitiesOnRay a (path.toEndpoint (congrArg PresentationShape.fan same).symm).val x u =
      centerMultiplicitiesOnRay b path (same ▸ x) u := by
  subst b
  rfl

/-- Transport a path's center indices to its endpoint presentation `a`. -/
def centerIndexToEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) :
    let actual := (path.toEndpoint (congrArg PresentationShape.fan same).symm).val
    (Fin path.edges.length ⊕ Fin b.labels.size) ≃ (Fin actual.edges.length ⊕ Fin a.labels.size) :=
  (finCongr (congrArg List.length (path.toEndpoint (congrArg PresentationShape.fan same).symm).property).symm).sumCongr
    (finCongr (congrArg (fun p : PresentationShape => p.labels.size) same).symm)

/-- The transported center has the same proximity, incidence, and multiplicity. -/
theorem centerData_toEndpoint {a b : PresentationShape} (same : a = b)
    {base : Fan} (path : Fan.StarPath base b.fan) (x : a.LatticeCoordinates) (u : Fin base.rays.size)
    (c : Fin path.edges.length ⊕ Fin b.labels.size) :
    let actual := (path.toEndpoint (congrArg PresentationShape.fan same).symm).val
    let d := centerIndexToEndpoint same path c
    (IsProperCenter a actual d ↔ IsProperCenter b path c) ∧
      (OnBaseRay a actual u d ↔ OnBaseRay b path u c) ∧
      centerMultiplicity a actual x d = centerMultiplicity b path (same ▸ x) c := by
  subst b
  have index : centerIndexToEndpoint (rfl : a = a) path c = c := by
    cases c <;> rfl
  dsimp only
  rw [index]
  exact ⟨Iff.rfl, Iff.rfl, rfl⟩

/-- Reframing a presentation leaves corner indices fixed and transports the label indices. -/
@[expose] def inFrameCenterIndex (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) :
    (Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) ≃ (Fin path.edges.length ⊕ Fin p.labels.size) :=
  (Equiv.refl (Fin path.edges.length)).sumCongr (finCongr (p.inFrame_labelCount e))

@[simp] theorem inFrameCenterIndex_corner (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (i : Fin path.edges.length) :
    inFrameCenterIndex p e path (.inl i) = .inl i := (rfl)

@[simp] theorem inFrameCenterIndex_label (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (j : Fin (p.inFrame e).labels.size) :
    inFrameCenterIndex p e path (.inr j) = .inr (finCongr (p.inFrame_labelCount e) j) := (rfl)

/-- A center in the original frame lies over the indicated ray of the base fan. -/
def OnFramedBaseRay (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size) : Fin path.edges.length ⊕ Fin p.labels.size → Prop :=
  Sum.elim (fun i => path.rayIncidence u i ≠ 0) (fun j => p.labels[j] = e.rays (path.rayPosition u))

theorem onFramedBaseRay_def (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size) :
    OnFramedBaseRay p e path u =
      Sum.elim (fun i => path.rayIncidence u i ≠ 0) (fun j => p.labels[j] = e.rays (path.rayPosition u)) := by
  unfold OnFramedBaseRay
  rfl

@[simp] theorem onFramedBaseRay_corner_iff (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size) (i : Fin path.edges.length) :
    OnFramedBaseRay p e path u (.inl i) ↔ path.rayIncidence u i ≠ 0 := by
  rw [onFramedBaseRay_def, Sum.elim_inl]

@[simp] theorem onFramedBaseRay_label_iff (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size) (j : Fin p.labels.size) :
    OnFramedBaseRay p e path u (.inr j) ↔ p.labels[j] = e.rays (path.rayPosition u) := by
  rw [onFramedBaseRay_def, Sum.elim_inr]

/-- In a framed path incidence of a label is tested at the image of the strict ray. -/
theorem onBaseRay_inFrame (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (u : Fin base.rays.size)
    (c : Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) :
    OnBaseRay (p.inFrame e) path u c ↔
      OnFramedBaseRay p e path u (inFrameCenterIndex p e path c) := by
  cases c with
  | inl i =>
    rw [inFrameCenterIndex_corner, onFramedBaseRay_corner_iff]
    exact onBaseRay_inl (p.inFrame e) path u i
  | inr j =>
    refine (onBaseRay_inr (p.inFrame e) path u j).trans ?_
    simp only [inFrameCenterIndex_label, onFramedBaseRay_label_iff]
    rw [← p.inFrame_label e j]
    exact e.rays.injective.eq_iff.symm

/-- Pair the class with the framed corner or label class in the original presentation. -/
def framedCenterMultiplicity (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (x : p.LatticeCoordinates) : Fin path.edges.length ⊕ Fin p.labels.size → ℤ :=
  let pair := (p.fan.gram p.labels.size).toBilin' x
  Sum.elim (fun i => pair (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
    (fun j => pair (p.exceptional j))

theorem framedCenterMultiplicity_def (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (x : p.LatticeCoordinates) :
    let pair := (p.fan.gram p.labels.size).toBilin' x
    framedCenterMultiplicity p e path x =
      Sum.elim (fun i => pair (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)))
        (fun j => pair (p.exceptional j)) := by
  unfold framedCenterMultiplicity
  rfl

@[simp] theorem framedCenterMultiplicity_corner (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    framedCenterMultiplicity p e path x (.inl i) =
      (p.fan.gram p.labels.size).toBilin' x (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)) := by
  rw [framedCenterMultiplicity_def, Sum.elim_inl]

@[simp] theorem framedCenterMultiplicity_label (p : PresentationShape) {f base : Fan} (e : Fan.FrameChange f p.fan)
    (path : Fan.StarPath base f) (x : p.LatticeCoordinates) (j : Fin p.labels.size) :
    framedCenterMultiplicity p e path x (.inr j) = (p.fan.gram p.labels.size).toBilin' x (p.exceptional j) := by
  rw [framedCenterMultiplicity_def, Sum.elim_inr]

/-- Multiplicity in the normalized presentation is the pairing after applying the frame map. -/
theorem centerMultiplicity_inFrame (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (c : Fin path.edges.length ⊕ Fin (p.inFrame e).labels.size) :
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) c =
      framedCenterMultiplicity p e path x (inFrameCenterIndex p e path c) := by
  let q := p.inFrame e
  let normalizedPath : Fan.StarPath base q.fan := path
  let A := p.inFramePullback e
  let B := (p.fan.gram p.labels.size).toBilin' x
  have pair (z : q.LatticeCoordinates) :
      (q.fan.gram q.labels.size).toBilin' (A.symm x) z = B (A z) := by
    have h := (p.inFramePullback_pairing e (A.symm x) z).symm
    change _ = (p.fan.gram p.labels.size).toBilin' (A (A.symm x)) (A z) at h
    rwa [A.apply_symm_apply] at h
  cases c with
  | inl i =>
    change centerMultiplicity q normalizedPath (A.symm x) (.inl i) =
      B (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i))
    refine (centerMultiplicity_corner q normalizedPath (A.symm x) i).trans ?_
    rw [pair]
    exact congrArg B (p.inFramePullback_family e (fun r => path.cornerExceptional r i))
  | inr j =>
    change centerMultiplicity q normalizedPath (A.symm x) (.inr j) = B (p.exceptional (finCongr (p.inFrame_labelCount e) j))
    rw [centerMultiplicity_label, pair]
    exact congrArg B (p.inFramePullback_exceptional e j)

/-- A corner keeps its index when normalizing the frame. -/
theorem centerMultiplicity_inFrame_corner (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (i : Fin path.edges.length) :
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) (.inl i) =
      (p.fan.gram p.labels.size).toBilin' x (e.coordinates p.labels.size (path.cornerExceptional p.labels.size i)) := by
  have eq := centerMultiplicity_inFrame p e path x (.inl i)
  simp only [inFrameCenterIndex_corner, framedCenterMultiplicity_corner] at eq
  exact eq

/-- A label in the new frame is read via the label index in the old frame. -/
theorem centerMultiplicity_inFrame_label (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (j : Fin (p.inFrame e).labels.size) :
    centerMultiplicity (p.inFrame e) path ((p.inFramePullback e).symm x) (.inr j) =
      (p.fan.gram p.labels.size).toBilin' x (p.exceptional (finCongr (p.inFrame_labelCount e) j)) := by
  have eq := centerMultiplicity_inFrame p e path x (.inr j)
  simp only [inFrameCenterIndex_label, framedCenterMultiplicity_label] at eq
  exact eq

open Classical in
/-- Read the incident center multiplicities on any base ray in the original frame. -/
theorem centerMultiplicitiesOnRay_inFrame (p : PresentationShape) {f base : Fan}
    (e : Fan.FrameChange f p.fan) (path : Fan.StarPath base f) (x : p.LatticeCoordinates)
    (u : Fin base.rays.size) :
    centerMultiplicitiesOnRay (p.inFrame e) path ((p.inFramePullback e).symm x) u =
      (Finset.univ.filter (OnFramedBaseRay p e path u)).val.map (framedCenterMultiplicity p e path x) := by
  -- Use the path at the normalized endpoint for both the index type and the incidence test.
  let q := p.inFrame e
  let normalizedPath : Fan.StarPath base q.fan := path
  let indices : (Fin normalizedPath.edges.length ⊕ Fin q.labels.size) ≃
      (Fin path.edges.length ⊕ Fin p.labels.size) := inFrameCenterIndex p e path
  let incident := OnBaseRay q normalizedPath u
  let centers := Finset.univ.filter incident
  have mapped : centers.map indices.toEmbedding = Finset.univ.filter (OnFramedBaseRay p e path u) := by
    dsimp only [centers]
    rw [Finset.map_filter, Finset.map_univ_equiv]
    apply Finset.filter_congr
    intro c _
    obtain ⟨c, rfl⟩ := indices.surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact onBaseRay_inFrame p e path u c
  have values : centerMultiplicitiesOnRay (p.inFrame e) path ((p.inFramePullback e).symm x) u =
      centers.val.map (centerMultiplicity q normalizedPath ((p.inFramePullback e).symm x)) := rfl
  rw [values, ← mapped, Finset.map_val indices.toEmbedding centers, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c _
  exact centerMultiplicity_inFrame p e path x c

/-- The strict base ray leaves zero or one unit after subtracting the incident multiplicities. -/
theorem onBaseRay_multiplicity_bounds (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (u : Fin f.rays.size)
    (boundary : let strict := (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass (path.rayPosition u))
      0 ≤ strict ∧ strict ≤ 1) :
    let total := (p.fan.gram p.labels.size).toBilin' H
      (path.pullback p.labels.size (f.toricBoundary p.labels.size u))
    let mult := ∑ c with OnBaseRay p path u c, centerMultiplicity p path H c
    total - 1 ≤ mult ∧ mult ≤ total := by
  let M := centerMultiplicity p path H
  let B := (p.fan.gram p.labels.size).toBilin'
  let all := Finset.univ.filter (OnBaseRay p path u)
  have hcorner (i : Fin path.edges.length) :
      (if OnBaseRay p path u (.inl i) then M (.inl i) else 0) =
        B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i := by
    rcases path.rayIncidence_zero_or_one u i with h | h
    · simp only [onBaseRay_inl, h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    · simp [M, B, h]
  have htot : (∑ c ∈ all, M c) =
      (∑ i, B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i) +
        ∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i) := by
    unfold all
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp_rw [hcorner]
    rw [Finset.sum_filter]
    simp only [onBaseRay_inr, M, centerMultiplicity_label, B]
  let x := (path.coordinates p.labels.size).symm H
  have hp : B H (path.pullback p.labels.size (f.toricBoundary p.labels.size u)) =
      (f.gram p.labels.size).toBilin' x.1 (f.toricBoundary p.labels.size u) := by
    rw [Fan.StarPath.pullback_apply, ← (path.coordinates p.labels.size).apply_symm_apply H]
    rw [Fan.StarPath.coordinates_pairing]
    simp [x]
  have hrest := p.pairing_boundary_at_base_ray path H u
  change B H (p.boundaryClass (path.rayPosition u)) =
    (f.gram p.labels.size).toBilin' x.1 (f.toricBoundary p.labels.size u) -
      (∑ i, B H (path.cornerExceptional p.labels.size i) * path.rayIncidence u i) -
      (∑ i with p.labels[i] = path.rayPosition u, B H (p.exceptional i)) at hrest
  change 0 ≤ B H (p.boundaryClass (path.rayPosition u)) ∧ B H (p.boundaryClass (path.rayPosition u)) ≤ 1 at boundary
  rw [hrest] at boundary
  change B H _ - 1 ≤ (∑ c ∈ all, M c) ∧ (∑ c ∈ all, M c) ≤ B H _
  rw [hp, htot]
  omega

/-- The intersection with the base ray bounds the total multiplicity of any incident subset. -/
theorem onBaseRay_multiplicity_le (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates) (u : Fin f.rays.size)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : let strict := (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass (path.rayPosition u))
      0 ≤ strict ∧ strict ≤ 1)
    (centers : Finset (Fin path.edges.length ⊕ Fin p.labels.size))
    (incident : ∀ c ∈ centers, OnBaseRay p path u c) :
    (∑ c ∈ centers, centerMultiplicity p path H c) ≤
      (p.fan.gram p.labels.size).toBilin' H (path.pullback p.labels.size (f.toricBoundary p.labels.size u)) := by
  let M := centerMultiplicity p path H
  let all := Finset.univ.filter (OnBaseRay p path u)
  have hsub : centers ⊆ all := fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, incident c hc⟩
  have hsum : (∑ c ∈ centers, M c) ≤ ∑ c ∈ all, M c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => nonnegative c
  exact hsum.trans (onBaseRay_multiplicity_bounds p path H u boundary).2

/-- At each corner the strict-boundary inequality bounds its incident multiplicities. -/
theorem corner_proximity_of_nonneg (p : PresentationShape)
    {f : Fan} (path : Fan.StarPath f p.fan) (H : p.LatticeCoordinates)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    (i : Fin path.edges.length) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size j)
    (∑ j, m j * path.cornerIncidence i j) +
      (∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k)) ≤ m i := by
  have pair := p.pairing_boundary_at_corner path H i
  have bound := boundary (path.cornerPosition i)
  dsimp only at pair ⊢
  omega

/-- An earlier corner dominates every later corner incident to it. -/
theorem cornerMultiplicity_le_of_incidence (p : PresentationShape)
    {base : Fan} (path : Fan.StarPath base p.fan) (H : p.LatticeCoordinates)
    (nonnegative : ∀ c, 0 ≤ centerMultiplicity p path H c)
    (boundary : ∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' H (p.boundaryClass u))
    {i j : Fin path.edges.length} (incident : path.cornerIncidence i j ≠ 0) :
    centerMultiplicity p path H (.inl j) ≤ centerMultiplicity p path H (.inl i) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let C (k : Fin path.edges.length) := B H (path.cornerExceptional p.labels.size k)
  have corners (k : Fin path.edges.length) : 0 ≤ C k * path.cornerIncidence i k := by
    apply mul_nonneg
    · simpa only [C, B, ← centerMultiplicity_corner] using nonnegative (.inl k)
    · rcases path.cornerIncidence_zero_or_one i k with h | h
      · exact h.symm ▸ le_rfl
      · exact h.symm ▸ zero_le_one
  have labels : 0 ≤ ∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k) :=
    Finset.sum_nonneg fun k _ => by
      simpa only [centerMultiplicity_label, B] using nonnegative (.inr k)
  have bound := Finset.single_le_sum (fun k _ => corners k) (Finset.mem_univ j)
  have one := (path.cornerIncidence_zero_or_one i j).resolve_left incident
  rw [one, mul_one] at bound
  have all := corner_proximity_of_nonneg p path H boundary i
  change (∑ k, C k * path.cornerIncidence i k) +
      (∑ k with p.labels[k] = path.cornerPosition i, B H (p.exceptional k)) ≤ C i at all
  simp only [centerMultiplicity_corner]
  change C j ≤ C i
  omega

open PresentationShape (centerClass centerClass_inl centerClass_inr)

/-- The interior-label classes are exactly the centers meeting the whole boundary nonnegatively. -/
theorem centerClass_boundary_nonnegative_iff (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (i : Fin path.edges.length ⊕ Fin p.labels.size) :
    (∀ u, 0 ≤ (p.fan.gram p.labels.size).toBilin' (centerClass p path i) (p.boundaryClass u)) ↔
      ∃ j, i = Sum.inr j := by
  cases i with
  | inl i =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro nonnegative
    let B := (p.fan.gram p.labels.size).toBilin' (centerClass p path (.inl i))
    have corners (j : Fin path.edges.length) :
        B (path.cornerExceptional p.labels.size j) = if j = i then -1 else 0 := by
      simpa only [B, centerClass_inl, Sum.inl.injEq, eq_comm] using
        PresentationShape.centerClass_pairing p path (.inl i) (.inl j)
    have labels (j : Fin p.labels.size) : B (p.exceptional j) = 0 := by
      simpa only [B, centerClass_inr, reduceCtorEq, ite_false] using
        PresentationShape.centerClass_pairing p path (.inl i) (.inr j)
    -- Pair the strict boundary class against the selected total-transform corner.
    have intersection : B (p.boundaryClass (path.cornerPosition i)) = B (path.cornerExceptional p.labels.size i) -
        (∑ j, B (path.cornerExceptional p.labels.size j) * path.cornerIncidence i j) -
          ∑ j with p.labels[j] = path.cornerPosition i, B (p.exceptional j) :=
      p.pairing_boundary_at_corner path (centerClass p path (.inl i)) i
    rw [corners, ite_eq_left rfl] at intersection
    simp only [corners, labels, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      path.cornerIncidence_eq_zero i i le_rfl, mul_zero, Finset.sum_const_zero, sub_zero] at intersection
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (intersection ▸ nonnegative (path.cornerPosition i))
  | inr i =>
    refine ⟨fun _ => ⟨i, rfl⟩, fun _ u => ?_⟩
    rw [centerClass_inr]
    have symmetric := Matrix.isSymm_toBilin'_iff_isSymm.mpr (p.fan.gram_isSymm p.labels.size)
    rw [symmetric.eq, p.boundaryClass_pairing_exceptional]
    split <;> decide

/-- A correspondence preserving the directed marked rays and center classes identifies the interior labels. -/
theorem centerEquiv_label_iff {p q : PresentationShape}
    (source : Fan.StarPath f p.fan) (target : Fan.StarPath g q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size)
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (rays u))
    (centers : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size))
    (center : ∀ i, L (centerClass q target i) = centerClass p source (centers i))
    (i : Fin target.edges.length ⊕ Fin q.labels.size) :
    (∃ j, centers i = Sum.inr j) ↔ ∃ j, i = Sum.inr j := by
  rw [← centerClass_boundary_nonnegative_iff p source, ← centerClass_boundary_nonnegative_iff q target]
  constructor
  · intro nonnegative u
    have h := nonnegative (rays u)
    rw [← boundary, ← center, pairing] at h
    exact h
  · intro nonnegative u
    have h := nonnegative (rays.symm u)
    rw [← pairing, center, boundary, rays.apply_symm_apply] at h
    exact h

/-- The frame and label correspondence that realize a marked auxiliary lattice isometry. -/
structure DecoratedFrame (p q : PresentationShape)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size) where
  /-- The frame change from the second decorated fan to the first. -/
  frame : Fan.FrameChange q.fan p.fan
  frame_rays : frame.rays = rays
  /-- The label correspondence from the second presentation to the first. -/
  labels : Fin q.labels.size ≃ Fin p.labels.size
  support : ∀ i, p.labels[labels i] = frame.rays q.labels[i]
  boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (frame.rays u)
  action : L.toLinearMap = Fan.reindexCoordinates (frame.rays.sumCongr labels)

/-- Build a decorated frame from a correspondence of centers respecting their rays. -/
def DecoratedFrame.ofCenters {p q : PresentationShape} {f g : Fan}
    (source : Fan.StarPath f p.fan) (target : Fan.StarPath g q.fan)
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rays : Fin q.fan.rays.size ≃ Fin p.fan.rays.size)
    (succ : ∀ u, rays (finRotate _ u) = finRotate _ (rays u))
    (pairing : ∀ x y, (p.fan.gram p.labels.size).toBilin' (L x) (L y) =
      (q.fan.gram q.labels.size).toBilin' x y)
    (boundary : ∀ u, L (q.boundaryClass u) = p.boundaryClass (rays u))
    (centers : { e : (Fin target.edges.length ⊕ Fin q.labels.size) ≃ (Fin source.edges.length ⊕ Fin p.labels.size) //
      ∀ i, L (centerClass q target i) = centerClass p source (e i) }) : DecoratedFrame p q L rays := by
  have right (i : Fin target.edges.length ⊕ Fin q.labels.size) :
      (centers.val i).isRight ↔ i.isRight :=
    Sum.isRight_iff.trans ((centerEquiv_label_iff source target L rays pairing boundary
      centers.val centers.property i).trans Sum.isRight_iff.symm)
  let labels := centers.val.restrictSumRight right
  have exceptional (i : Fin q.labels.size) : L (q.exceptional i) = p.exceptional (labels i) := by
    have h := centers.property (.inr i)
    rw [← centers.val.inr_restrictSumRight_apply right i] at h
    simpa only [centerClass_inr] using h
  have support (i : Fin q.labels.size) : p.labels[labels i] = rays q.labels[i] := by
    have h := pairing (q.boundaryClass q.labels[i]) (q.exceptional i)
    rw [boundary, exceptional, p.boundaryClass_pairing_exceptional,
      q.boundaryClass_pairing_exceptional, ite_eq_left rfl] at h
    by_contra unequal
    rw [ite_eq_right unequal] at h
    omega
  have toric (u : Fin q.fan.rays.size) :
      L (q.fan.toricBoundary q.labels.size u) = p.fan.toricBoundary p.labels.size (rays u) := by
    rw [q.toricBoundary_eq_boundary_add_exceptional, p.toricBoundary_eq_boundary_add_exceptional,
      map_add, boundary, map_sum]
    congr 1
    apply Finset.sum_equiv labels
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [support i, rays.injective.eq_iff]
    · intro i _
      exact exceptional i
  let frame := Fan.FrameChange.ofWallCoefficients rays succ (fun u => by
    have h := pairing (q.fan.toricBoundary q.labels.size u) (q.fan.toricBoundary q.labels.size u)
    rw [toric, p.fan.toricBoundary_square, q.fan.toricBoundary_square] at h
    exact neg_injective h)
  have frame_rays : frame.rays = rays := Fan.FrameChange.ofWallCoefficients_rays _ _ _
  refine ⟨frame, frame_rays, labels, fun i => ?_, fun u => ?_, ?_⟩
  · rw [frame_rays]
    exact support i
  · rw [frame_rays]
    exact boundary u
  · rw [frame_rays]
    apply (Pi.basisFun ℤ (q.fan.RemainingRay ⊕ Fin q.labels.size)).ext
    intro i
    rw [Pi.basisFun_apply, Fan.reindexCoordinates_single]
    cases i with
    | inl j =>
      simp only [LinearEquiv.coe_coe, Fan.basisIndex_inl, Equiv.sumCongr_apply, Sum.map_inl]
      rw [← q.fan.toricBoundary_remaining, ← p.fan.toricBoundary_eq_reduce]
      exact toric j.val
    | inr j =>
      simp only [LinearEquiv.coe_coe, Fan.basisIndex_inr, Equiv.sumCongr_apply, Sum.map_inr,
        Fan.reduce_exceptional_unit]
      exact exceptional j

end ClusterFactorization
