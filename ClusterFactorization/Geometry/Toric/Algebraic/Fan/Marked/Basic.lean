/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.History.Basic
public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Basic

/-!
# Input and combinatorial validation

The boundary cycle is aligned with the rays by a cyclic shift. The lattice
conditions on the contracted boundary are checked separately from this shape.
-/

public section

namespace ClusterFactorization

/-- Finite input data for a decorated fan with a specified boundary subdivision history. -/
@[ext] structure RawPresentation where
  /-- Candidate primitive rays in positive cyclic order. -/
  rays : Array (ℤ × ℤ)
  /-- The position of the ray carrying each interior label. -/
  labels : Array ℕ
  /-- The number of components before the boundary subdivisions. -/
  n : ℕ
  /-- The edge to subdivide at each step, indexed in the cycle at that step. -/
  nodeHistory : Array ℕ
  /-- The ray position corresponding to each vertex position in the final cycle. -/
  finalCycleMap : Array ℕ
  deriving DecidableEq, Repr

/-- The rays, label positions and directed boundary history of a presentation. -/
structure PresentationShape where
  /-- The validated ray cycle. -/
  fan : Fan
  /-- The ray carrying each interior label, with its index bounded by the ray count. -/
  labels : Array (Fin fan.rays.size)
  /-- The number of components before the boundary subdivisions. -/
  n : ℕ
  /-- The directed boundary cycle obtained by replaying the subdivisions. -/
  cycle : Boundary.Cycle n
  /-- The subdivisions linking the minimal boundary to `cycle`. -/
  history : Boundary.History n cycle
  cycle_length : cycle.vertices.length = fan.rays.size
  /-- The ray corresponding to the first vertex. This determines the cyclic correspondence. -/
  offset : Fin fan.rays.size

/-- Match a position in the directed cycle to its ray. -/
@[expose] def PresentationShape.rayOfVertex (p : PresentationShape) :
    Fin p.cycle.vertices.length ≃ Fin p.fan.rays.size :=
  Fin.cycleIndices p.cycle_length p.offset

/-- Serialize the exact fan, labels and directed history in their current numbering. -/
@[expose] def PresentationShape.toRaw (p : PresentationShape) : RawPresentation where
  rays := p.fan.rays
  labels := p.labels.map Fin.val
  n := p.n
  nodeHistory := p.history.edgeIndices.toArray
  finalCycleMap := Array.ofFn (fun i => (p.rayOfVertex i).val)

namespace PresentationShape

theorem toRaw_finalCycleMap (p : PresentationShape) :
    p.toRaw.finalCycleMap = Array.ofFn (fun i => (p.rayOfVertex i).val) := rfl

/-- The ray vector at a label. -/
@[expose] def charge (p : PresentationShape) (i : Fin p.labels.size) : ℤ × ℤ :=
  p.fan.rays[p.labels[i]]

/-- The primitive charge at a label is nonzero. -/
theorem charge_ne_zero (p : PresentationShape) (i : Fin p.labels.size) : p.charge i ≠ 0 := by
  intro hz
  have hd := p.fan.smoothCycle.det_succ p.labels[i]
  change rayDet (p.charge i) p.fan.rays[finRotate _ p.labels[i]] = 1 at hd
  simp [hz, rayDet, Matrix.det_fin_two_of] at hd

/-- Two independent supporting rays certify that the charge image has rank two. -/
def HasRankTwoCharges (p : PresentationShape) : Prop :=
  ∃ i j : Fin p.labels.size, rayDet (p.charge i) (p.charge j) ≠ 0

theorem hasRankTwoCharges_iff (p : PresentationShape) :
    p.HasRankTwoCharges ↔ ∃ i j : Fin p.labels.size, rayDet (p.charge i) (p.charge j) ≠ 0 :=
  Iff.rfl

instance (p : PresentationShape) : Decidable p.HasRankTwoCharges :=
  decidable_of_iff _ (p.hasRankTwoCharges_iff).symm

/-- The vertex-to-ray correspondence is addition by the stored offset modulo the cycle length. -/
theorem rayOfVertex_val (p : PresentationShape) (i : Fin p.cycle.vertices.length) :
    (p.rayOfVertex i).val = (i.val + p.offset.val) % p.fan.rays.size := by
  rfl

/-- The cyclic boundary-to-ray marking preserves successor positions. -/
theorem rayOfVertex_succ (p : PresentationShape) (i : Fin p.cycle.vertices.length) :
    p.rayOfVertex (finRotate _ i) = finRotate _ (p.rayOfVertex i) :=
  Fin.cycleIndices_succ p.cycle_length p.offset i

/-- Identify rays by their positions in the directed marked boundaries. -/
@[expose] def boundaryRayEquiv
    (p q : PresentationShape) (size : q.cycle.vertices.length = p.cycle.vertices.length) :
    Fin q.fan.rays.size ≃ Fin p.fan.rays.size :=
  (q.rayOfVertex.symm.trans (finCongr size)).trans p.rayOfVertex

theorem boundaryRayEquiv_rayOfVertex (p q : PresentationShape)
    (size : q.cycle.vertices.length = p.cycle.vertices.length) (i : Fin q.cycle.vertices.length) :
    p.boundaryRayEquiv q size (q.rayOfVertex i) = p.rayOfVertex (finCongr size i) := by
  simp only [boundaryRayEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem boundaryRayEquiv_succ
    (p q : PresentationShape) (size : q.cycle.vertices.length = p.cycle.vertices.length)
    (u : Fin q.fan.rays.size) :
    p.boundaryRayEquiv q size (finRotate _ u) = finRotate _ (p.boundaryRayEquiv q size u) := by
  have back : q.rayOfVertex.symm (finRotate _ u) = finRotate _ (q.rayOfVertex.symm u) := by
    apply q.rayOfVertex.injective
    rw [q.rayOfVertex_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change p.rayOfVertex (finCongr size (q.rayOfVertex.symm (finRotate _ u))) = _
  rw [back, Fin.finCongr_rotate, p.rayOfVertex_succ]
  rfl

/-- Perform a star step at a directed boundary edge. Old label identities are transported along
their old rays, and the new vertex is recorded in the subdivision history. -/
@[expose] def starSubdivide (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    PresentationShape :=
  let j := p.rayOfVertex edge
  let hn := p.history.minimal_le
  { fan := p.fan.starSubdivide j
    labels := p.labels.map (p.fan.starSubdivideLift j)
    n := p.n
    cycle := p.cycle.subdivide hn edge
    history := .insert p.history hn edge
    cycle_length := by rw [Boundary.Cycle.length_subdivide, Fan.starSubdivide_size, p.cycle_length]
    offset := p.fan.starSubdivideLift j p.offset }

/-- No labels are created or removed by the decorated star step. -/
theorem starSubdivide_labelCount (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).labels.size = p.labels.size := by
  exact Array.size_map

/-- Every interior label stays on the lift of its original ray. -/
theorem starSubdivide_label (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin p.labels.size) :
    (p.starSubdivide edge).labels[finCongr (p.starSubdivide_labelCount edge).symm i] =
      p.fan.starSubdivideLift (p.rayOfVertex edge) p.labels[i] := by
  exact Array.getElem_map _ _

/-- A decorated star preserves the integer charge at every interior label. -/
theorem starSubdivide_charge (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin p.labels.size) :
    (p.starSubdivide edge).charge (finCongr (p.starSubdivide_labelCount edge).symm i) =
      p.charge i := by
  let q := p.starSubdivide edge
  let lift : Fin p.fan.rays.size → Fin q.fan.rays.size :=
    p.fan.starSubdivideLift (p.rayOfVertex edge)
  have hl : q.labels[finCongr (p.starSubdivide_labelCount edge).symm i] = lift p.labels[i] :=
    p.starSubdivide_label edge i
  exact (congrArg (fun j : Fin q.fan.rays.size => q.fan.rays[j.val]'j.isLt) hl).trans
    (p.fan.starSubdivide_get_lift (p.rayOfVertex edge) p.labels[i])

/-- A star subdivision preserves two linearly independent charges. -/
theorem starSubdivide_hasRankTwoCharges (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (charges : p.HasRankTwoCharges) : (p.starSubdivide edge).HasRankTwoCharges := by
  obtain ⟨i, j, independent⟩ := (p.hasRankTwoCharges_iff).mp charges
  let e := finCongr (p.starSubdivide_labelCount edge).symm
  exact ⟨e i, e j, by rw [p.starSubdivide_charge edge i, p.starSubdivide_charge edge j]; exact independent⟩

/-- The inserted ray carries no interior label. -/
theorem starSubdivide_label_ne_inserted (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin (p.starSubdivide edge).labels.size) :
    (p.starSubdivide edge).labels[i] ≠ p.fan.starSubdivideInserted (p.rayOfVertex edge) := by
  let e := finCongr (p.starSubdivide_labelCount edge)
  have h := p.starSubdivide_label edge (e i)
  change (p.starSubdivide edge).labels[e.symm (e i)] =
    p.fan.starSubdivideLift (p.rayOfVertex edge) p.labels[e i] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  exact p.fan.starSubdivideLift_ne_inserted _ _

/-- The new cyclic alignment sends every old boundary vertex to the lift of its ray. -/
theorem starSubdivide_rayOfVertex (p : PresentationShape) (edge i : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).rayOfVertex (p.cycle.subdivideLift p.history.minimal_le edge i) =
      p.fan.starSubdivideLift (p.rayOfVertex edge) (p.rayOfVertex i) := by
  apply Fin.ext
  have h := congrArg Fin.val (Fin.finCycle_succAbove_insert (finCongr p.cycle_length edge)
    (finCongr p.cycle_length i) p.offset)
  simp only [finCycle_apply, Fin.val_add, Fin.succAbove_succ_val, finCongr_apply, Fin.val_cast] at h
  calc
    _ = ((p.cycle.subdivideLift p.history.minimal_le edge i).val +
        (p.starSubdivide edge).offset.val) % (p.starSubdivide edge).fan.rays.size :=
      (p.starSubdivide edge).rayOfVertex_val _
    _ = _ := by
      simp only [rayOfVertex_val, starSubdivide, Boundary.Cycle.subdivideLift, Fan.starSubdivideLift,
        Fan.starSubdivide_size, finCongr_apply, Fin.val_cast, Fin.succAbove_succ_val]
      exact h

/-- The inserted boundary vertex corresponds to the inserted ray. -/
theorem starSubdivide_rayOfInsertedVertex (p : PresentationShape)
    (edge : Fin p.cycle.vertices.length) :
    (p.starSubdivide edge).rayOfVertex (p.cycle.subdivideInserted p.history.minimal_le edge) =
      p.fan.starSubdivideInserted (p.rayOfVertex edge) := by
  apply Fin.ext
  have h := congrArg Fin.val (Fin.finCycle_inserted (finCongr p.cycle_length edge) p.offset)
  simp only [finCycle_apply, Fin.val_add, Fin.succAbove_succ_val, finCongr_apply, Fin.val_cast,
    Fin.val_succ] at h
  calc
    _ = ((p.cycle.subdivideInserted p.history.minimal_le edge).val +
        (p.starSubdivide edge).offset.val) % (p.starSubdivide edge).fan.rays.size :=
      (p.starSubdivide edge).rayOfVertex_val _
    _ = _ := by
      simp only [rayOfVertex_val, starSubdivide, Boundary.Cycle.subdivideInserted, Fan.starSubdivideLift,
        Fan.starSubdivideInserted, Fan.starSubdivide_size, finCongr_apply, Fin.val_cast,
        Fin.succAbove_succ_val, Fin.val_succ]
      exact h

/-- Failures of the inverse star operation on a decorated presentation. -/
inductive UnstarError
  | labeledRay
  | boundary (error : Boundary.History.EraseError)
  | fan (error : Fan.UnstarError)
  | inconsistentAlignment
  deriving DecidableEq, Repr

/-- The old ray index obtained by skipping the deleted ray at `q`. -/
def rayIndexBeforeErase (q i : ℕ) : ℕ :=
  if i < q then i else i + 1

theorem rayIndexBeforeErase_def (q i : ℕ) : rayIndexBeforeErase q i = if i < q then i else i + 1 :=
  (rfl)

/-- A decorated inverse star result preserves the ray of each surviving boundary vertex. -/
structure UnstarResult (p : PresentationShape) (q : Fin p.fan.rays.size) where
  /-- The decorated presentation after the inverse star subdivision. -/
  shape : PresentationShape
  fan_ok : p.fan.unstarSubdivide q = .ok shape.fan
  labels_avoid : ∀ i : Fin p.labels.size, p.labels[i] ≠ q
  labels_size : shape.labels.size = p.labels.size
  n_eq : shape.n = p.n
  /-- The deletion of the corresponding boundary vertex from the contraction history. -/
  erasure : Boundary.History.Erasure p.cycle (p.rayOfVertex.symm q)
  cycle_eq : shape.cycle.vertices = erasure.cycle.vertices
  alignment : ∀ i : Fin erasure.cycle.vertices.length,
    (p.rayOfVertex (erasure.oldPosition i)).val =
      rayIndexBeforeErase q.val
        (shape.rayOfVertex (finCongr (congrArg List.length cycle_eq).symm i)).val

private def unstarShape (p : PresentationShape) (q : Fin p.fan.rays.size)
    (labelsAvoid : ∀ i : Fin p.labels.size, p.labels[i] ≠ q)
    (erasure : Boundary.History.Erasure p.cycle (p.rayOfVertex.symm q)) {fan : Fan}
    (fanResult : p.fan.unstarSubdivide q = .ok fan) : PresentationShape :=
  let moveIndex (i : Fin p.fan.rays.size) (hne : i ≠ q) := Fan.unstarSubdivideIndex q fanResult i hne
  let alignmentStart :=
    if h : p.offset = q then
      moveIndex (finRotate _ p.offset) (h ▸ p.fan.finRotate_ne_self p.offset)
    else moveIndex p.offset h
  { fan
    labels := Array.ofFn (fun i => moveIndex p.labels[i] (labelsAvoid i))
    n := p.n
    cycle := erasure.cycle
    history := erasure.history
    cycle_length := by rw [erasure.length_eq, p.cycle_length, Fan.unstarSubdivide_size fanResult]
    offset := alignmentStart }

/-- Remove an unlabeled ray that is a validated inverse star and the leaf of a boundary insertion
history. Check the induced cyclic alignment on all surviving vertices. -/
def unstarSubdivide (p : PresentationShape) (q : Fin p.fan.rays.size) :
    Except UnstarError (UnstarResult p q) := do
  if labelsAvoid : ∀ i : Fin p.labels.size, p.labels[i] ≠ q then
    let erasure ← (p.history.erase (p.rayOfVertex.symm q)).mapError .boundary
    match fanResult : p.fan.unstarSubdivide q with
    | .error error => throw (.fan error)
    | .ok fan =>
      let shape := p.unstarShape q labelsAvoid erasure fanResult
      if aligned : ∀ i : Fin erasure.cycle.vertices.length,
          (p.rayOfVertex (erasure.oldPosition i)).val =
            rayIndexBeforeErase q.val (shape.rayOfVertex i).val then
        return ⟨shape, fanResult, labelsAvoid, Array.size_ofFn, rfl, erasure, rfl, aligned⟩
      else
        throw .inconsistentAlignment
  else
    throw .labeledRay

/-- Successful inverse subdivision returns the actual history erasure and its remaining history. -/
theorem unstarSubdivide_erasure {p : PresentationShape} {q : Fin p.fan.rays.size}
    {r : UnstarResult p q} (checked : p.unstarSubdivide q = .ok r) :
    p.history.erase (p.rayOfVertex.symm q) = .ok r.erasure ∧ HEq r.shape.history r.erasure.history := by
  unfold unstarSubdivide at checked
  split at checked
  · rename_i labelsAvoid
    cases erased : p.history.erase (p.rayOfVertex.symm q) with
    | error err => simp only [erased, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok erasure =>
      simp only [erased, Except.mapError, bind, Except.bind] at checked
      split at checked
      · cases checked
      · split at checked
        · cases checked
          exact ⟨rfl, HEq.rfl⟩
        · cases checked
  · cases checked

/-- Removing an inserted unlabeled ray preserves the origin and all interior charges. -/
theorem unstarSubdivide_origin_and_charges {p : PresentationShape} {i : Fin p.fan.rays.size}
    {r : p.UnstarResult i} (checked : p.unstarSubdivide i = .ok r) :
    r.shape.fan.rays[r.shape.offset] = p.fan.rays[p.offset] ∧
    ∀ j : Fin r.shape.labels.size, r.shape.charge j = p.charge (finCongr r.labels_size j) := by
  have offset : p.offset ≠ i := by
    intro eq
    obtain ⟨erased, _⟩ := p.unstarSubdivide_erasure checked
    have id := p.history.erase_inserted_id erased
    let first : Fin p.cycle.vertices.length := ⟨0, p.cycle.positive_length⟩
    have atFirst : p.rayOfVertex first = p.offset := Fin.cycleIndices_first p.cycle_length p.offset first rfl
    have atErased : p.rayOfVertex.symm i = first :=
      p.rayOfVertex.symm_apply_eq.mpr (atFirst.trans eq).symm
    have firstInserted : p.n ≤ p.cycle.vertices[first].id :=
      (congrArg (fun k : Fin p.cycle.vertices.length => p.cycle.vertices[k].id) atErased) ▸ id
    change p.n ≤ (p.cycle.vertices[0]'p.cycle.positive_length).id at firstInserted
    rw [p.history.first_vertex_id] at firstInserted
    exact (Nat.not_le_of_lt p.history.base_pos) firstInserted
  unfold PresentationShape.unstarSubdivide at checked
  split at checked
  · rename_i avoids
    cases erased : p.history.erase (p.rayOfVertex.symm i) with
    | error err => simp only [erased, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok e =>
      simp only [erased, Except.mapError, bind, Except.bind] at checked
      split at checked
      · cases checked
      · rename_i f fanResult
        split at checked
        · rename_i aligned
          let res : p.UnstarResult i :=
            ⟨p.unstarShape i avoids e fanResult, fanResult, avoids, Array.size_ofFn, rfl, e, rfl, aligned⟩
          simp only [pure, Except.pure] at checked
          cases checked
          constructor
          · have target : res.shape.offset = Fan.unstarSubdivideIndex i fanResult p.offset offset := by
              change (if h : p.offset = i then Fan.unstarSubdivideIndex i fanResult (finRotate _ p.offset) _
                else Fan.unstarSubdivideIndex i fanResult p.offset h) = _
              rw [dite_eq_right offset]
            exact (congrArg (fun j : Fin f.rays.size => f.rays[j]) target).trans
              ((Fan.unstarSubdivideLift_ray res.fan_ok _).trans
                (congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (Fan.unstarSubdivideLift_index res.fan_ok p.offset offset)))
          · intro j
            let idx := finCongr res.labels_size j
            have atLabel : res.shape.labels[j] = Fan.unstarSubdivideIndex i fanResult p.labels[idx] (avoids idx) :=
              Array.getElem_ofFn _
            exact (congrArg (fun k : Fin f.rays.size => f.rays[k]) atLabel).trans
              ((Fan.unstarSubdivideLift_ray res.fan_ok _).trans
                (congrArg (fun k : Fin p.fan.rays.size => p.fan.rays[k]) (Fan.unstarSubdivideLift_index res.fan_ok _ _)))
        · cases checked
  · cases checked

private theorem rayIndexBeforeErase_lift (f : Fan) (edge i : Fin f.rays.size) :
    rayIndexBeforeErase (f.starSubdivideInserted edge).val i.val = (f.starSubdivideLift edge i).val := by
  simp only [rayIndexBeforeErase, Fan.starSubdivideInserted, Fan.starSubdivideLift,
    finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.succAbove_succ_val]
  split_ifs <;> omega

/-- Restoring the directed cycle and history restores the marking when all other fields are fixed. -/
theorem eq_of_restored_history (p : PresentationShape) {cycle : Boundary.Cycle p.n}
    (history : Boundary.History p.n cycle) (length : cycle.vertices.length = p.fan.rays.size)
    (same : (⟨cycle, history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) = ⟨p.cycle, p.history⟩) :
    (⟨p.fan, p.labels, p.n, cycle, history, length, p.offset⟩ : PresentationShape) = p := by
  obtain ⟨sameCycle, sameHistory⟩ := Sigma.mk.inj_iff.mp same
  subst cycle
  have exactHistory := eq_of_heq sameHistory
  subst history
  cases p
  rfl

private theorem rayOfVertex_val_cast {a b : PresentationShape} (same : a = b)
    (i : Fin a.cycle.vertices.length) :
    (a.rayOfVertex i).val =
      (b.rayOfVertex (finCongr (congrArg (fun s => s.cycle.vertices.length) same) i)).val := by
  subst b
  rfl

/-- An inverse step at the newest star succeeds and restores the exact decorated presentation. -/
theorem unstarSubdivide_starSubdivide (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    ∃ result, (p.starSubdivide edge).unstarSubdivide (p.fan.starSubdivideInserted (p.rayOfVertex edge)) =
      .ok result ∧ result.shape = p := by
  let f := p.fan
  let c := p.cycle
  let lower := p.history.minimal_le
  let j := p.rayOfVertex edge
  let x := p.starSubdivide edge
  let q : Fin x.fan.rays.size := f.starSubdivideInserted j
  let z := c.subdivideInserted lower edge
  have onRay : x.rayOfVertex z = q := p.starSubdivide_rayOfInsertedVertex edge
  have hz : x.rayOfVertex.symm q = z := x.rayOfVertex.symm_apply_eq.mpr onRay.symm
  have avoid : ∀ i : Fin x.labels.size, x.labels[i] ≠ q := p.starSubdivide_label_ne_inserted edge
  have fan : x.fan.unstarSubdivide q = .ok f := f.unstarSubdivide_starSubdivide j
  let erased := p.history.eraseNewest lower edge
  let erasure : Boundary.History.Erasure x.cycle (x.rayOfVertex.symm q) := hz.symm ▸ erased
  have undo : x.history.erase (x.rayOfVertex.symm q) = .ok erasure := by
    have general (v : Fin x.cycle.vertices.length) (h : v = z) :
        x.history.erase v = .ok (h.symm ▸ erased : Boundary.History.Erasure x.cycle v) := by
      subst v
      exact p.history.erase_inserted lower edge
    exact general _ hz
  -- Recover the original labels and rotation from the inverse fan subdivision.
  let out := x.unstarShape q avoid erasure fan
  have labels : out.labels = p.labels := by
    let labelLift := finCongr (p.starSubdivide_labelCount edge).symm
    have count : out.labels.size = p.labels.size := Array.size_ofFn.trans (p.starSubdivide_labelCount edge)
    apply Array.ext count
    intro i hi hp
    let idx : Fin p.labels.size := ⟨i, hp⟩
    let lifted := labelLift idx
    let unlift (r : { k : Fin x.fan.rays.size // k ≠ q }) := Fan.unstarSubdivideIndex q fan r.val r.property
    have images : (⟨x.labels[lifted], avoid lifted⟩ : { k : Fin x.fan.rays.size // k ≠ q }) =
        ⟨f.starSubdivideLift j p.labels[idx], f.starSubdivideLift_ne_inserted j p.labels[idx]⟩ :=
      Subtype.ext (p.starSubdivide_label edge idx)
    have application : out.labels[i] = unlift ⟨x.labels[lifted], avoid lifted⟩ := Array.getElem_ofFn _
    exact application.trans ((congrArg unlift images).trans (f.unstarSubdivideIndex_lift j p.labels[idx]))
  have origin : out.offset = p.offset := by
    -- The old origin survived, so evaluate the offset field in the nonerased branch.
    change (if h : x.offset = q then
      Fan.unstarSubdivideIndex q fan (finRotate _ x.offset) (h ▸ x.fan.finRotate_ne_self x.offset)
      else Fan.unstarSubdivideIndex q fan x.offset h) = _
    have h : x.offset ≠ q := f.starSubdivideLift_ne_inserted j p.offset
    rw [dite_eq_right h]
    exact f.unstarSubdivideIndex_lift j p.offset
  have history : (⟨erasure.cycle, erasure.history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) =
      ⟨p.cycle, p.history⟩ := erased.history_cast hz.symm
  have restores : out = p := by
    let restored := fun labels offset =>
      (⟨p.fan, labels, p.n, erasure.cycle, erasure.history, out.cycle_length, offset⟩ : PresentationShape)
    have fields : out = restored p.labels p.offset := congrArg₂ restored labels origin
    exact fields.trans (p.eq_of_restored_history erasure.history out.cycle_length history)
  -- Compare the restored marking with the survivor embedding in the subdivided cycle.
  have alignment : ∀ i : Fin erasure.cycle.vertices.length,
      (x.rayOfVertex (erasure.oldPosition i)).val =
        rayIndexBeforeErase q.val (out.rayOfVertex (finCongr rfl i)).val := by
    intro i
    let i₀ : Fin c.vertices.length := finCongr (congrArg (fun z => z.1.vertices.length) history) i
    have lift : erasure.oldPosition i = c.subdivideLift lower edge i₀ :=
      (erased.oldPosition_cast hz.symm i).trans (p.history.eraseNewest_oldPosition lower edge i₀)
    have same : (out.rayOfVertex (finCongr rfl i)).val = (p.rayOfVertex i₀).val :=
      rayOfVertex_val_cast restores (finCongr rfl i)
    calc
      _ = (x.rayOfVertex (c.subdivideLift lower edge i₀)).val := congrArg (fun j => (x.rayOfVertex j).val) lift
      _ = (f.starSubdivideLift j (p.rayOfVertex i₀)).val := congrArg Fin.val (p.starSubdivide_rayOfVertex edge i₀)
      _ = _ := (rayIndexBeforeErase_lift f j (p.rayOfVertex i₀)).symm.trans (congrArg (rayIndexBeforeErase q.val) same.symm)
  -- Use the named subdivided presentation to match the successful evaluator branches.
  change ∃ result : UnstarResult x q, x.unstarSubdivide q = .ok result ∧ result.shape = p
  unfold unstarSubdivide
  rw [dite_eq_left avoid, undo]
  dsimp only [Except.mapError, bind, Except.bind]
  split
  · rename_i error rejected
    rw [fan] at rejected
    cases rejected
  · rename_i candidate success
    have same : candidate = f := Except.ok.inj (success.symm.trans fan)
    subst candidate
    split
    · exact ⟨_, rfl, restores⟩
    · rename_i rejected
      exact (rejected alignment).elim


end PresentationShape

namespace RawPresentation

/-- Errors detected before computing the intersection lattice of a raw presentation. -/
inductive ShapeError
  | fan (error : Fan.InputError)
  | labelOutOfRange
  | history (error : Boundary.History.InputError)
  | cycleLengthMismatch
  | cycleMapLengthMismatch
  | noncyclicMap
  deriving DecidableEq, Repr

/-- Validate the finite ray, label and cycle data before checking the lattice. -/
def validateShape (raw : RawPresentation) : Except ShapeError PresentationShape := do
  let fan ← (Fan.validate raw.rays).mapError .fan
  let labels ← if h : ∀ i : Fin raw.labels.size, raw.labels[i] < fan.rays.size then
    pure (Array.ofFn fun i => (⟨raw.labels[i], h i⟩ : Fin fan.rays.size))
    else throw .labelOutOfRange
  let ⟨cycle, history⟩ ← (Boundary.History.validate raw.n raw.nodeHistory).mapError .history
  if hcycle : cycle.vertices.length = fan.rays.size then
    if hmap : raw.finalCycleMap.size = fan.rays.size then
      let offset := raw.finalCycleMap[0]'(by have := fan.smoothCycle.three_le; omega)
      if hoff : offset < fan.rays.size then
        if ∀ i : Fin raw.finalCycleMap.size, raw.finalCycleMap[i] =
            (i.val + offset) % fan.rays.size then
          return ⟨fan, labels, raw.n, cycle, history, hcycle, ⟨offset, hoff⟩⟩
        else throw .noncyclicMap
      else throw .noncyclicMap
    else throw .cycleMapLengthMismatch
  else throw .cycleLengthMismatch

end RawPresentation

/-- Shape validation recovers the exact numbering and history of a serialized presentation. -/
theorem PresentationShape.validateShape_toRaw (p : PresentationShape) : p.toRaw.validateShape = .ok p := by
  have hlabels (i : Fin p.toRaw.labels.size) :
      p.toRaw.labels[i] < p.fan.rays.size := by
    have bound : i.val < p.labels.size := by
      simpa only [PresentationShape.toRaw, Array.size_map] using i.isLt
    -- The raw labels are the original labels with their range proofs erased.
    change (p.labels.map Fin.val)[i.val]'(by simpa only [Array.size_map] using bound) < p.fan.rays.size
    rw [Array.getElem_map]
    exact (p.labels[i.val]'bound).isLt
  have hl : (Array.ofFn fun i : Fin p.toRaw.labels.size =>
      (⟨p.toRaw.labels[i], hlabels i⟩ : Fin p.fan.rays.size)) = p.labels := by
    apply Array.ext (by simp [PresentationShape.toRaw])
    intro i h1 h2
    apply Fin.ext
    simp only [PresentationShape.toRaw, Array.getElem_ofFn, Fin.getElem_fin, Array.getElem_map]
  have hmap : p.toRaw.finalCycleMap.size = p.fan.rays.size := by
    simp only [PresentationShape.toRaw, Array.size_ofFn, p.cycle_length]
  have hoffset (h : 0 < p.toRaw.finalCycleMap.size) :
      p.toRaw.finalCycleMap[0]'h = p.offset.val := by
    simp [PresentationShape.toRaw, p.rayOfVertex_val, Nat.mod_eq_of_lt p.offset.isLt]
  have hmapAt (i : Fin p.toRaw.finalCycleMap.size) :
      p.toRaw.finalCycleMap[i] = (i.val + p.offset.val) % p.fan.rays.size := by
    unfold PresentationShape.toRaw at i ⊢
    simp only [Fin.getElem_fin, Array.getElem_ofFn, p.rayOfVertex_val]
  unfold RawPresentation.validateShape
  have hfan : Fan.validate p.toRaw.rays = .ok p.fan := Fan.validate_complete p.fan.smoothCycle
  rw [hfan]
  simp only [Except.mapError, bind, Except.bind]
  rw [dite_eq_left hlabels, hl]
  simp only [pure, Except.pure]
  have hh : Boundary.History.validate p.toRaw.n p.toRaw.nodeHistory = .ok ⟨p.cycle, p.history⟩ :=
    p.history.validate_edgeIndices
  rw [hh]
  simp only [dite_eq_left hmap, hoffset, dite_eq_left p.offset.isLt, ite_eq_left hmapAt,
    dite_eq_left p.cycle_length]
  rfl

private theorem RawPresentation.eq_of_fields {a b : RawPresentation}
    (rays : a.rays = b.rays) (labels : a.labels = b.labels) (n : a.n = b.n)
    (history : a.nodeHistory = b.nodeHistory) (cycle : a.finalCycleMap = b.finalCycleMap) : a = b := by
  cases a
  cases b
  simp_all

/-- Shape validation retains every submitted ray, label, edge index and cycle position. -/
theorem RawPresentation.validateShape_serializes {raw : RawPresentation} {shape : PresentationShape}
    (checked : raw.validateShape = .ok shape) : shape.toRaw = raw := by
  unfold RawPresentation.validateShape at checked
  cases result : Fan.validate raw.rays with
  | error error => simp [result, Except.mapError, Except.bind, bind] at checked
  | ok fan =>
    have rays := Fan.validate_rays result
    simp only [result, Except.mapError, bind, Except.bind] at checked
    split at checked
    · rename_i validLabels
      cases found : Boundary.History.validate raw.n raw.nodeHistory with
      | error error =>
        simp only [found, pure, Except.pure] at checked
        cases checked
      | ok history =>
        obtain ⟨cycle, prior⟩ := history
        have edges := Boundary.History.validate_serializes found
        simp only [found, pure, Except.pure] at checked
        split at checked
        · rename_i length
          split at checked
          · rename_i count
            split at checked
            · rename_i offsetRange
              split at checked
              · rename_i cyclic
                cases checked
                refine RawPresentation.eq_of_fields rays ?_ rfl edges ?_
                · apply Array.ext (by simp [PresentationShape.toRaw])
                  intro i h₁ h₂
                  simp only [PresentationShape.toRaw, Array.getElem_ofFn, Array.getElem_map, Fin.getElem_fin]
                · apply Array.ext (by simpa [PresentationShape.toRaw] using length.trans count.symm)
                  intro i h₁ h₂
                  have h := cyclic ⟨i, h₂⟩
                  simp only [PresentationShape.toRaw, Fin.getElem_fin, Array.getElem_ofFn]
                  rw [PresentationShape.rayOfVertex_val]
                  exact h.symm
              · cases checked
            · cases checked
          · cases checked
        · cases checked
    · cases checked

/-- The serialized presentation determines the complete checked shape. -/
theorem PresentationShape.toRaw_injective : Function.Injective PresentationShape.toRaw := by
  intro p q h
  have hv := congrArg RawPresentation.validateShape h
  rw [p.validateShape_toRaw, q.validateShape_toRaw] at hv
  exact Except.ok.inj hv

end ClusterFactorization
