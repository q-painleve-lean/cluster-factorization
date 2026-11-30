/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Algebra.Cluster.Factorization.Move.Frame

import Mathlib.Logic.Equiv.Fintype

/-! # Frame, label, and orientation changes of a decorated fan -/

public section

namespace ClusterFactorization.PresentationShape

/-- Failed finite conditions of a change of frame, label numbering, or orientation. -/
inductive EquivalenceError
  | badFrameDeterminant
  | badLabelPermutation
  | badBoundaryShift
  | badFan (error : Fan.InputError)
  | invalidPullback (error : InputError)
  deriving DecidableEq, Repr

/-- Transport the fan through an orientation-preserving integer frame. -/
def reframe (p : PresentationShape) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Except EquivalenceError ValidInput :=
  if unit : A.det = 1 then
    match hf : Fan.validate (p.fan.rays.map (Fan.frameRay A)) with
    | .error error => .error (.badFan error)
    | .ok fan => do
      let source ← p.coordinatesWithShape.mapError (.invalidPullback ∘ .source)
      let frame := p.fan.frameChangeOfMap fan A unit (Fan.validate_rays hf)
      return (p.frameStep frame source).input
  else .error .badFrameDeterminant

/-- A known unimodular image of a checked presentation replays as its certified frame step. -/
theorem reframe_eq (source : CoordinateData) (f : Fan) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (unit : A.det = 1) (rays : f.rays = source.shape.fan.rays.map (Fan.frameRay A)) :
    source.shape.reframe A =
      .ok (source.shape.frameStep (source.shape.fan.frameChangeOfMap f A unit rays) ⟨source, rfl⟩).input := by
  have success : Fan.validate (source.shape.fan.rays.map (Fan.frameRay A)) = .ok f := by
    rw [← rays]
    exact Fan.validate_complete f.smoothCycle
  unfold reframe
  rw [dite_eq_left unit]
  split
  · rename_i err failed
    rw [success] at failed
    cases failed
  · rename_i fan found
    have he := Except.ok.inj (found.symm.trans success)
    subst fan
    rw [source.coordinatesWithShape_eq]
    rfl

/-- Renumber the labels without changing the fan and marked boundary. -/
@[expose] def relabelShape (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) : PresentationShape :=
  { p with labels := Array.ofFn (fun i => p.labels[σ i]) }

@[expose] def relabelIndices (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    Fin (p.relabelShape σ).labels.size ≃ Fin p.labels.size :=
  (finCongr (Array.size_ofFn (f := fun i => p.labels[σ i]))).trans σ

private def relabelBasis (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :=
  (Equiv.refl p.fan.RemainingRay).sumCongr (p.relabelIndices σ)

/-- The induced auxiliary pullback permutes the exceptional coordinates. -/
def relabelPullback (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size)) :
    p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (p.relabelBasis σ)

theorem relabel_label (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) : (p.relabelShape σ).labels[i] = p.labels[p.relabelIndices σ i] :=
  Array.getElem_ofFn i.isLt

private theorem relabelPullback_single (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ (Pi.single i 1) = Pi.single (p.relabelBasis σ i) 1 := by
  funext j
  change (Pi.single i 1 : (p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size) → ℤ) ((p.relabelBasis σ).symm j) = _
  simp only [Pi.single_apply, (p.relabelBasis σ).symm_apply_eq]

theorem relabelPullback_toric (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ (p.fan.toricBoundary (p.relabelShape σ).labels.size u) =
      p.fan.toricBoundary p.labels.size u := by
  funext j
  cases j with
  | inl j =>
    change p.fan.toricBoundary (p.relabelShape σ).labels.size u (.inl j) = _
    exact p.fan.toricBoundary_rayCoordinate _ _ u j
  | inr j =>
    change p.fan.toricBoundary (p.relabelShape σ).labels.size u (.inr ((p.relabelIndices σ).symm j)) =
      p.fan.toricBoundary p.labels.size u (.inr j)
    simp [Fan.toricBoundary_eq_reduce, Fan.reduce_label_apply]

theorem relabelPullback_exceptional (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin (p.relabelShape σ).labels.size) :
    p.relabelPullback σ ((p.relabelShape σ).exceptional i) = p.exceptional (p.relabelIndices σ i) :=
  p.relabelPullback_single σ (.inr i)

private theorem relabelPullback_pairing (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (x y : (p.relabelShape σ).LatticeCoordinates) :
    (p.fan.gram p.labels.size).toBilin' (p.relabelPullback σ x) (p.relabelPullback σ y) =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' x y := by
  let A : p.fan.Coordinates (p.relabelShape σ).labels.size ≃ₗ[ℤ] p.LatticeCoordinates := p.relabelPullback σ
  have commutes : ((p.fan.gram p.labels.size).toBilin').comp A.toLinearMap A.toLinearMap =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℤ (p.fan.RemainingRay ⊕ Fin (p.relabelShape σ).labels.size))
    intro i j
    rw [Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.BilinForm.comp_apply]
    change (p.fan.gram p.labels.size).toBilin' (A (Pi.single i 1)) (A (Pi.single j 1)) =
      (p.fan.gram (p.relabelShape σ).labels.size).toBilin' (Pi.single i 1) (Pi.single j 1)
    dsimp only [A]
    rw [relabelPullback_single, relabelPullback_single, Matrix.toBilin'_single, Matrix.toBilin'_single]
    exact p.fan.gram_labelEquiv (p.relabelIndices σ) i j
  exact congrArg (fun B : LinearMap.BilinForm ℤ ((p.relabelShape σ).LatticeCoordinates) => B x y) commutes

private theorem relabelPullback_boundary (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (u : Fin p.fan.rays.size) : p.relabelPullback σ ((p.relabelShape σ).boundaryClass u) = p.boundaryClass u := by
  let q := p.relabelShape σ
  have formula : (q.boundaryClass u : p.fan.Coordinates q.labels.size) =
      p.fan.toricBoundary q.labels.size u - ∑ i with q.labels[i] = u,
        (Pi.single (.inr i) (1 : ℤ) : p.fan.Coordinates q.labels.size) := by
    unfold boundaryClass exceptional
    rfl
  change p.relabelPullback σ (q.boundaryClass u) = p.boundaryClass u
  rw [formula, map_sub, map_sum, relabelPullback_toric, boundaryClass]
  congr 1
  apply Finset.sum_equiv (p.relabelIndices σ)
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (p.relabelShape σ).labels[i] = u ↔ _
    exact Iff.of_eq (congrArg (fun j => j = u) (p.relabel_label σ i))
  · intro i _
    exact p.relabelPullback_exceptional σ i

theorem relabel_rayOfVertex (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (i : Fin p.cycle.vertices.length) : (p.relabelShape σ).rayOfVertex i = p.rayOfVertex i := by
  apply Fin.ext
  have h := (p.relabelShape σ).rayOfVertex_val (show Fin (p.relabelShape σ).cycle.vertices.length from i)
  exact h.trans (p.rayOfVertex_val i).symm

/-- Renumber the labels of a checked presentation and compute its exact minimal action. -/
def relabelStep (p : PresentationShape) (σ : Equiv.Perm (Fin p.labels.size))
    (source : { c : CoordinateData // c.shape = p }) : ValidInput.AuxiliaryStep (q := p.relabelShape σ) (p.relabelPullback σ) source := by
  have count : (p.relabelShape σ).labels.size = p.labels.size := Array.size_ofFn
  have dim := congrArg (p.fan.rays.size - 2 + ·) count
  refine ValidInput.ofMarkedAuxiliary (p := p) (q := p.relabelShape σ) (p.relabelPullback σ) (p.relabelPullback_pairing σ) dim rfl rfl rfl ?_ ?_ ?_ source
  · intro i
    have h : (p.relabelShape σ).rayOfVertex (finCongr (congrArg List.length
      (show (p.relabelShape σ).cycle.vertices = p.cycle.vertices from rfl)).symm i) = p.rayOfVertex i :=
      p.relabel_rayOfVertex σ i
    rw [h]
    exact p.relabelPullback_boundary σ (p.rayOfVertex i)
  · let term (i : Fin p.cycle.vertices.length) : p.fan.Coordinates (p.relabelShape σ).labels.size :=
      (p.cycle.vertices[i].weight : ℤ) • (p.relabelShape σ).boundaryClass ((p.relabelShape σ).rayOfVertex i)
    change (p.relabelPullback σ) (∑ i, term i) = p.weightedBoundary
    rw [map_sum]
    unfold weightedBoundary
    apply Finset.sum_congr rfl
    intro i _
    let a : ℤ := p.cycle.vertices[i].weight
    let D (u : Fin p.fan.rays.size) : p.fan.Coordinates (p.relabelShape σ).labels.size :=
      (p.relabelShape σ).boundaryClass u
    have h : term i = a • D (p.rayOfVertex i) :=
      congrArg (fun u => a • D u) (p.relabel_rayOfVertex σ i)
    calc
      _ = p.relabelPullback σ (a • D (p.rayOfVertex i)) := congrArg (p.relabelPullback σ) h
      _ = a • p.relabelPullback σ (D (p.rayOfVertex i)) := map_smul _ _ _
      _ = _ := congrArg (a • ·) (p.relabelPullback_boundary σ (p.rayOfVertex i))
  · let term (u : Fin p.fan.rays.size) : p.fan.Coordinates (p.relabelShape σ).labels.size :=
      (p.relabelShape σ).boundaryClass u
    change (p.relabelPullback σ) (-∑ i, term i) = p.canonicalClass
    rw [map_neg, map_sum]
    unfold canonicalClass
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro u _
    exact p.relabelPullback_boundary σ u

private def permOfInjective {m : ℕ} (f : Fin m → Fin m) (inj : Function.Injective f) : Equiv.Perm (Fin m) :=
  (Function.Embedding.toEquivRange ⟨f, inj⟩).trans <|
    Equiv.subtypeUnivEquiv fun i => Finite.surjective_of_injective inj i

private theorem permOfInjective_apply {m : ℕ} (f : Fin m → Fin m) (inj : Function.Injective f) (i : Fin m) :
    permOfInjective f inj i = f i := by
  unfold permOfInjective
  rfl

/-- Renumber the labels. The submitted array gives an old label for each new label. -/
def relabel (p : PresentationShape) (permutation : Array ℕ) :
    Except EquivalenceError ValidInput := do
  if hsize : permutation.size = p.labels.size then
    let entry (i : Fin p.labels.size) := permutation[i.val]'(hsize.symm ▸ i.isLt)
    if hbounds : ∀ i, entry i < p.labels.size then
      let labelIndex (i : Fin p.labels.size) : Fin p.labels.size := ⟨entry i, hbounds i⟩
      if inj : ∀ a b, labelIndex a = labelIndex b → a = b then
        let source ← p.coordinatesWithShape.mapError (.invalidPullback ∘ .source)
        return (p.relabelStep (permOfInjective labelIndex (by intro a b h; exact inj a b h)) source).input
      else
        throw .badLabelPermutation
    else
      throw .badLabelPermutation
  else
    throw .badLabelPermutation

/-- The validator replays a known label permutation as the certified auxiliary step. -/
theorem relabel_eq (source : CoordinateData) (σ : Equiv.Perm (Fin source.shape.labels.size)) :
    source.shape.relabel (Array.ofFn fun i => (σ i).val) =
      .ok (source.shape.relabelStep σ ⟨source, rfl⟩).input := by
  let p := source.shape
  let permutation := Array.ofFn fun i => (σ i).val
  have size : permutation.size = p.labels.size := Array.size_ofFn
  let entry (i : Fin p.labels.size) := permutation[i.val]'(size.symm ▸ i.isLt)
  have entry_eq (i : Fin p.labels.size) : entry i = (σ i).val := Array.getElem_ofFn _
  have bounds (i : Fin p.labels.size) : entry i < p.labels.size := entry_eq i ▸ (σ i).isLt
  let label (i : Fin p.labels.size) : Fin p.labels.size := ⟨entry i, bounds i⟩
  have label_eq (i : Fin p.labels.size) : label i = σ i := Fin.ext (entry_eq i)
  have injective : ∀ a b, label a = label b → a = b := fun a b h =>
    σ.injective ((label_eq a).symm.trans (h.trans (label_eq b)))
  have agree : permOfInjective label (by intro a b h; exact injective a b h) = σ :=
    Equiv.ext fun i => (permOfInjective_apply _ _ i).trans (label_eq i)
  change p.relabel permutation = _
  unfold relabel
  rw [dite_eq_left size, dite_eq_left (show ∀ i, entry i < p.labels.size from bounds)]
  rw [dite_eq_left (show ∀ a b, label a = label b → a = b from injective)]
  rw [source.coordinatesWithShape_eq]
  exact congrArg (fun e => Except.ok (p.relabelStep e ⟨source, rfl⟩).input) agree


private def reflectRay (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)

private def reflectedRays (p : PresentationShape) : Array (ℤ × ℤ) :=
  haveI := p.offset.neZero
  Array.ofFn fun i : Fin p.fan.rays.size => reflectRay p.fan.rays[(Fin.reflectIndices rfl) i]

private theorem reflectedRays_smooth (p : PresentationShape) : IsSmoothCycle p.reflectedRays := by
  have := p.offset.neZero
  let size : p.reflectedRays.size = p.fan.rays.size := Array.size_ofFn
  let e := (finCongr size).trans (Equiv.neg (Fin p.fan.rays.size))
  apply p.fan.isSmoothCycle_of_reflected _ e
  · intro i
    change finRotate _ (-(finCongr size (finRotate _ i))) = -(finCongr size i)
    rw [Fin.finCongr_rotate, finRotate_apply, finRotate_apply, neg_add, add_assoc, neg_add_cancel, add_zero]
  · intro i
    change (Array.ofFn fun j : Fin p.fan.rays.size =>
      reflectRay p.fan.rays[(Fin.reflectIndices rfl) j])[i.val] = _
    exact Array.getElem_ofFn _

private def reflectedPresentation (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) :
    PresentationShape :=
  haveI := p.offset.neZero
  let lift := Fin.reflectIndices size
  let reflected := p.history.reflect
  ⟨f, p.labels.map lift, p.n, reflected.cycle, reflected.history,
    reflected.length_eq.trans (p.cycle_length.trans size), lift p.offset⟩

private def reflectedGeneratorIndex (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) :
    let q := p.reflectedPresentation f size
    (Fin q.fan.rays.size ⊕ Fin q.labels.size) ≃ (Fin p.fan.rays.size ⊕ Fin p.labels.size) :=
  haveI := p.offset.neZero
  (Fin.reflectIndices size).symm.sumCongr (finCongr Array.size_map)

private theorem reflectedRayIndex_cast {n m : ℕ} [NeZero n] [NeZero m] (size : n = m) (i : Fin n) :
    Fin.reflectIndices rfl (finCongr size i) = Fin.reflectIndices size i := by
  subst m
  rfl

private theorem reflectedRays_at (p : PresentationShape) {f : Fan} (size : p.fan.rays.size = f.rays.size)
    (rays : f.rays = p.reflectedRays) (i : Fin p.fan.rays.size) :
    have := p.offset.neZero
    f.rays[Fin.reflectIndices size i] = reflectRay p.fan.rays[i] := by
  have := p.offset.neZero
  let j := Fin.reflectIndices rfl i
  have bound : j.val < p.reflectedRays.size := by
    rw [reflectedRays, Array.size_ofFn]
    exact j.isLt
  have h := congrArg (fun a : Array (ℤ × ℤ) => a[j.val]?) rays
  rw [← Array.some_getElem_eq_getElem? _ _ (size ▸ j.isLt),
    ← Array.some_getElem_eq_getElem? _ _ bound] at h
  apply (Option.some.inj h).trans
  simp only [reflectedRays, Array.getElem_ofFn]
  have eq : (⟨j.val, j.isLt⟩ : Fin p.fan.rays.size) = j := rfl
  rw [eq]
  change reflectRay p.fan.rays[-(-i)] = _
  exact congrArg (fun k : Fin p.fan.rays.size => reflectRay p.fan.rays[k]) (neg_neg i)

private theorem reflectedRays_twice (p : PresentationShape) {f : Fan} (size : p.fan.rays.size = f.rays.size)
    (rays : f.rays = p.reflectedRays) : (p.reflectedPresentation f size).reflectedRays = p.fan.rays := by
  let q := p.reflectedPresentation f size
  have := p.offset.neZero
  have : NeZero f.rays.size := size ▸ p.offset.neZero
  change q.reflectedRays = p.fan.rays
  apply Array.ext (by simp only [reflectedRays, Array.size_ofFn]; exact size.symm)
  intro j _ hj
  let i : Fin p.fan.rays.size := ⟨j, hj⟩
  have h := p.reflectedRays_at size rays i
  simp only [reflectedRays, Array.getElem_ofFn]
  change reflectRay f.rays[Fin.reflectIndices rfl (finCongr size i)] = _
  have eq := congrArg (fun k : Fin f.rays.size => reflectRay f.rays[k]) (reflectedRayIndex_cast size i)
  refine eq.trans (congrArg reflectRay h |>.trans ?_)
  simp [reflectRay, i]

private theorem eq_of_restored_history (p : PresentationShape) {cycle : Boundary.Cycle p.n}
    (history : Boundary.History p.n cycle) (length : cycle.vertices.length = p.fan.rays.size)
    (same : (⟨cycle, history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) = ⟨p.cycle, p.history⟩) :
    (⟨p.fan, p.labels, p.n, cycle, history, length, p.offset⟩ : PresentationShape) = p := by
  obtain ⟨sameCycle, sameHistory⟩ := Sigma.mk.inj_iff.mp same
  subst cycle
  have exactHistory := eq_of_heq sameHistory
  subst history
  cases p
  rfl

private theorem reflectedPresentation_twice (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) :
    (p.reflectedPresentation f size).reflectedPresentation p.fan size.symm = p := by
  let q := p.reflectedPresentation f size
  have := p.offset.neZero
  have : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let back := Fin.reflectIndices size.symm
  have restore (i : Fin p.fan.rays.size) : back (forward i) = i := by
    change Fin.reflectIndices size.symm (forward i) = _
    rw [← Fin.reflectIndices_symm size, Equiv.symm_apply_apply]
  have labels : (p.labels.map forward).map back = p.labels := by
    rw [Array.map_map]
    simp [Function.comp_def, restore]
  change (⟨p.fan, (p.labels.map forward).map back, p.n, q.history.reflect.cycle, q.history.reflect.history,
    _, back (forward p.offset)⟩ : PresentationShape) = p
  rw [labels, restore p.offset]
  exact eq_of_restored_history p _ _ p.history.reflect_reflect

private theorem reindex_reflected_character {p q : Fan} {r s : ℕ} (e : Fin p.rays.size ≃ Fin q.rays.size)
    (labels : Fin s ≃ Fin r) (rays : ∀ i : Fin p.rays.size, q.rays[e i] = reflectRay p.rays[i]) (m : ℤ × ℤ) :
    (LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.symm.sumCongr labels)) (q.characterRelations s m) =
      p.characterRelations r (reflectRay m) := by
  funext j
  cases j with
  | inl j =>
    change m.1 * q.rays[e j].1 + m.2 * q.rays[e j].2 =
      m.1 * p.rays[j].1 + (-m.2) * p.rays[j].2
    rw [rays j]
    simp only [reflectRay, mul_neg, neg_mul]
  | inr _ => rfl

private theorem reflectedGeneratorIndex_twice (p : PresentationShape) (f : Fan)
    (size : p.fan.rays.size = f.rays.size) :
    HEq ((p.reflectedPresentation f size).reflectedGeneratorIndex p.fan size.symm)
      (p.reflectedGeneratorIndex f size).symm := by
  let q := p.reflectedPresentation f size
  have := p.offset.neZero
  have : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let back := Fin.reflectIndices size.symm
  have inverse : back.symm = forward := Fin.reflectIndices_symm size.symm
  have equalLabels : (q.reflectedPresentation p.fan size.symm).labels.size = p.labels.size :=
    congrArg (fun t : PresentationShape => t.labels.size) (p.reflectedPresentation_twice f size)
  have compare {n : ℕ} (same : n = p.labels.size) (reindex : n = q.labels.size) :
      HEq (back.symm.sumCongr (finCongr reindex))
        (forward.symm.sumCongr (finCongr (Array.size_map :
          q.labels.size = p.labels.size))).symm := by
    subst n
    apply heq_of_eq
    rw [Equiv.sumCongr_symm, Equiv.symm_symm, inverse]
    rfl
  exact compare equalLabels Array.size_map

private theorem reflectedFullGram {p q : Fan} {r s : ℕ}
    (e : Fin p.rays.size ≃ Fin q.rays.size) (labels : Fin r ≃ Fin s)
    (succ : ∀ i, e (finRotate _ i) = (finRotate _).symm (e i))
    (rays : ∀ i, q.rays[e i] = reflectRay p.rays[i])
    (i j : Fin p.rays.size ⊕ Fin r) :
    q.fullGram s (e.sumCongr labels i) (e.sumCongr labels j) = p.fullGram r i j := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Fan.fullGram, labels.injective.eq_iff]
  have pred (i : Fin p.rays.size) : e ((finRotate _).symm i) = finRotate _ (e i) := by
    have h := succ ((finRotate p.rays.size).symm i)
    rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply] at h
    exact h.symm
  have wall : q.wallCoefficient (e i) = p.wallCoefficient i := by
    simp only [Fan.wallCoefficient]
    change rayDet q.rays[(finRotate q.rays.size).symm (e i)] q.rays[finRotate q.rays.size (e i)] = _
    have hnext := congrArg (fun a : Fin q.rays.size => q.rays[a]) (succ i)
    have hprev := congrArg (fun a : Fin q.rays.size => q.rays[a]) (pred i)
    rw [← hnext, ← hprev, rays, rays]
    simp [reflectRay, rayDet, Matrix.det_fin_two_of]
    ring
  rw [← succ, ← pred, wall]
  simp only [e.injective.eq_iff]
  rw [add_comm (if j = finRotate p.rays.size i then (1 : ℤ) else 0)]

private theorem boundaryData_of_reindex {p q : PresentationShape}
    (L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates)
    (rename : Equiv.Perm ℕ) (e : Fin q.cycle.vertices.length ≃ Fin p.cycle.vertices.length)
    (vertices : ∀ i, q.cycle.vertices[i] = { p.cycle.vertices[e i] with id := rename p.cycle.vertices[e i].id })
    (boundary : ∀ i, L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (e i))) :
    (p.markedBoundaryClasses.map (Prod.map rename L.symm)).Perm q.markedBoundaryClasses ∧
      L q.weightedBoundary = p.weightedBoundary := by
  constructor
  · let entries (i : Fin p.cycle.vertices.length) :=
      (rename p.cycle.vertices[i].id, L.symm (p.boundaryClass (p.rayOfVertex i)))
    have positions : ((List.finRange q.cycle.vertices.length).map e).Perm
        (List.finRange p.cycle.vertices.length) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
        (List.nodup_finRange _)).mpr
      intro i
      simp only [List.mem_finRange, iff_true]
      exact List.mem_map.mpr ⟨e.symm i, List.mem_finRange _, e.apply_symm_apply _⟩
    have h := positions.symm.map entries
    rw [List.map_map] at h
    have targetEntries : (List.finRange q.cycle.vertices.length).map (entries ∘ e) =
        q.markedBoundaryClasses := by
      change _ = (List.finRange q.cycle.vertices.length).map _
      apply List.map_congr_left
      intro i _
      exact Prod.ext (congrArg Boundary.Vertex.id (vertices i)).symm
        ((congrArg L.symm (boundary i)).symm.trans (L.symm_apply_apply _))
    have sourceEntries : p.markedBoundaryClasses.map (Prod.map rename L.symm) =
        (List.finRange p.cycle.vertices.length).map entries := by
      rw [PresentationShape.markedBoundaryClasses, List.map_map]
      apply List.map_congr_left
      intro i _
      rfl
    rw [sourceEntries, ← targetEntries]
    exact h
  · simp only [weightedBoundary, map_sum, map_smul]
    apply Fintype.sum_equiv e
    intro i
    have weight := congrArg Boundary.Vertex.weight (vertices i)
    exact congrArg₂ (fun (w : ℕ) (v : p.LatticeCoordinates) => (w : ℤ) • v) weight (boundary i)

private theorem validateReflectedPresentation (source : CoordinateData) (f : Fan)
    (size : source.shape.fan.rays.size = f.rays.size) (rays : f.rays = source.shape.reflectedRays) :
    let p := source.shape
    let q := p.reflectedPresentation f size
    ∃ action, ValidInput.validateMarkedStep p q rfl ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
      (Fan.reindexCoordinates (p.reflectedGeneratorIndex f size)) = .ok action ∧ action.source = source := by
  let p := source.shape
  let q := p.reflectedPresentation f size
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  let forward := Fin.reflectIndices size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  let e := p.reflectedGeneratorIndex f size
  have onRays : ∀ i : Fin p.fan.rays.size, f.rays[forward i] = reflectRay p.fan.rays[i] :=
    p.reflectedRays_at size rays
  have backRays (i : Fin f.rays.size) : p.fan.rays[forward.symm i] = reflectRay f.rays[i] := by
    have h := congrArg reflectRay (onRays (forward.symm i))
    rw [show f.rays[forward (forward.symm i)] = f.rays[i] from
      congrArg (fun j : Fin f.rays.size => f.rays[j]) (forward.apply_symm_apply i)] at h
    simpa [reflectRay] using h.symm
  have kill (m : ℤ × ℤ) :
      p.fan.reduce p.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) (q.fan.characterRelations q.labels.size m)) = 0 := by
    change p.fan.reduce p.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (forward.symm.sumCongr labels))
      (f.characterRelations q.labels.size m)) = 0
    rw [reindex_reflected_character forward labels onRays, p.fan.reduce_character]
  have backKill (m : ℤ × ℤ) :
      q.fan.reduce q.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e.symm)
        (p.fan.characterRelations p.labels.size m)) = 0 := by
    change f.reduce q.labels.size ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (forward.symm.sumCongr labels).symm)
      (p.fan.characterRelations p.labels.size m)) = 0
    have h := reindex_reflected_character forward.symm labels.symm backRays m
    rw [Equiv.symm_symm] at h
    rw [Equiv.sumCongr_symm, Equiv.symm_symm, h, f.reduce_character]
  let L := Fan.reindexCoordinatesEquiv e kill backKill
  have frame (i : Fin f.rays.size) :
      forward.symm (finRotate _ i) = (finRotate _).symm (forward.symm i) := by
    change (Fin.reflectIndices size).symm (finRotate _ i) = _
    rw [Fin.reflectIndices_symm, Fin.reflectIndices_succ]
  have pairing (x y : q.LatticeCoordinates) :
      (p.fan.gram p.labels.size).toBilin' (L x) (L y) = (q.fan.gram q.labels.size).toBilin' x y :=
    Fan.reindexCoordinates_pairing e (reflectedFullGram forward.symm labels frame backRays) x y
  have label_at (i : Fin q.labels.size) : forward.symm q.labels[i] = p.labels[labels i] := by
    have count : q.labels.size = p.labels.size := Array.size_map
    have bound : i.val < p.labels.size := count ▸ i.isLt
    change forward.symm ((p.labels.map forward)[i.val]'i.isLt) = p.labels[i.val]'bound
    have h := Array.getElem_map forward (xs := p.labels) (i := i.val) i.isLt
    exact (congrArg forward.symm h).trans (forward.symm_apply_apply _)
  have toric (u : Fin q.fan.rays.size) :
      L (q.fan.toricBoundary q.labels.size u) = p.fan.toricBoundary p.labels.size (forward.symm u) := by
    change Fan.reindexCoordinates e (q.fan.toricBoundary q.labels.size u) = _
    rw [q.fan.toricBoundary_eq_reduce, p.fan.toricBoundary_eq_reduce,
      Fan.reindexCoordinates_reduce e kill, Fan.reindexGenerators_single]
    rfl
  have exceptional (i : Fin q.labels.size) : L (q.exceptional i) = p.exceptional (labels i) := by
    change Fan.reindexCoordinates e (Pi.single (.inr i) 1) = Pi.single (.inr (labels i)) 1
    rw [← q.fan.reduce_exceptional_unit, Fan.reindexCoordinates_reduce e kill,
      Fan.reindexGenerators_single]
    exact p.fan.reduce_exceptional_unit _ _
  have boundary := map_boundaryClass_of_reindex L.toLinearMap forward.symm labels label_at toric exceptional
  let r := p.history.reflect
  let _ : NeZero q.cycle.vertices.length := ⟨q.cycle.positive_length.ne'⟩
  have ray (i : Fin q.cycle.vertices.length) : q.rayOfVertex i = forward (p.rayOfVertex (r.indices i)) := by
    exact Fin.reflectIndices_cycleIndices p.cycle_length q.cycle_length size r.length_eq p.offset i
  have markedAt (i : Fin q.cycle.vertices.length) :
      L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (r.indices i)) := by
    change L.toLinearMap (q.boundaryClass (q.rayOfVertex i)) = _
    rw [boundary, ray]
    exact congrArg p.boundaryClass (forward.symm_apply_apply _)
  let rename := Boundary.History.reflectId p.history.base_pos
  obtain ⟨marked, weighted⟩ := boundaryData_of_reindex L rename r.indices p.history.reflect_vertices_at markedAt
  have canonical : L q.canonicalClass = p.canonicalClass := by
    simp only [canonicalClass, map_neg, map_sum]
    apply congrArg Neg.neg
    exact Fintype.sum_equiv forward.symm _ _ boundary
  let marker : BoundaryMarking p.n := ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
  have minimal (i : Fin p.n) : rename i.val = (marker.vertices.symm i).val := by
    rw [← BoundaryMarking.symm_vertices, show marker.symm = marker from BoundaryMarking.symm_reversing _]
    rw [show marker.vertices i = _ from BoundaryMarking.vertices_reversing_zero p.history.base_pos i]
    exact Boundary.History.reflectId_lt _ i.isLt
  have history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      p.history.reverseInsertions q.history.reverseInsertions := by
    change List.Forall₂ _ p.history.reverseInsertions r.history.reverseInsertions
    rw [p.history.reflect_reverseInsertions, List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    refine ⟨Boundary.History.reflectId_ge _ (p.history.reverseInsertions_id_ge ha), ?_⟩
    intro i
    change (if i = a.tailId then (1 : ℤ) else 0) + (if i = a.headId then 1 else 0) =
      (if rename i = rename a.headId then 1 else 0) + (if rename i = rename a.tailId then 1 else 0)
    simp only [rename.injective.eq_iff, add_comm]
  have rank : q.fan.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size := by
    change f.rays.size - 2 + q.labels.size = p.fan.rays.size - 2 + p.labels.size
    rw [show q.labels.size = p.labels.size from Array.size_map, ← size]
  exact ValidInput.validateMarkedStep_of_reindexing (q := q) source rfl marker L pairing rank rename minimal
    history marked weighted canonical

/-- Reverse the ray order, transport by the fixed determinant-minus-one frame, and
reflect the directed boundary history. -/
def reverseOrientation (p : PresentationShape) : Except EquivalenceError ValidInput := do
  match hf : Fan.validate p.reflectedRays with
  | .error _ => False.elim (by
    rw [Fan.validate_complete p.reflectedRays_smooth] at hf
    cases hf)
  | .ok fan =>
    have size : p.fan.rays.size = fan.rays.size := Eq.symm <|
      (congrArg Array.size (Fan.validate_rays hf)).trans Array.size_ofFn
    let q := p.reflectedPresentation fan size
    let pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
      Fan.reindexCoordinates (p.reflectedGeneratorIndex fan size)
    (ValidInput.validateMarkedStep p q rfl ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ pullback).mapError
      .invalidPullback

/-- Change the first ray of the array while retaining the marked boundary vertices. -/
def rotateRays (p : PresentationShape) (shift : Fin p.fan.rays.size) :
    Except EquivalenceError ValidInput := do
  let source ← p.coordinatesWithShape.mapError (.invalidPullback ∘ .source)
  return (p.frameStep (p.fan.rotateRaysFrame shift) source).input

theorem rotateRays_eq (source : CoordinateData) (shift : Fin source.shape.fan.rays.size) :
    source.shape.rotateRays shift =
      .ok (source.shape.frameStep (source.shape.fan.rotateRaysFrame shift) ⟨source, rfl⟩).input := by
  unfold rotateRays
  rw [source.coordinatesWithShape_eq]
  rfl

private def rotatedPresentation (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) : PresentationShape :=
  ⟨p.fan, p.labels, p.n, r.cycle, r.history, r.length_eq.trans p.cycle_length, p.rayOfVertex r.origin⟩

/-- Renumber the directed boundary so that the old minimal vertex `shift` becomes zero. -/
def rotateBoundary (p : PresentationShape) (shift : Fin p.n) :
    Except EquivalenceError ValidInput := do
  let some rotated := p.history.rotate shift | throw .badBoundaryShift
  let q := p.rotatedPresentation rotated
  (ValidInput.validateMarkedStep p q rfl ⟨.preserving, shift⟩ LinearMap.id).mapError .invalidPullback

private theorem rotatedPresentation_rayOfVertex (p : PresentationShape) {shift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) (i : Fin r.cycle.vertices.length) :
    (p.rotatedPresentation r).rayOfVertex i = p.rayOfVertex (r.indices i) := by
  have := r.origin.neZero
  apply Fin.ext
  calc
    _ = (i.val + (p.rayOfVertex r.origin).val) % p.fan.rays.size :=
      (p.rotatedPresentation r).rayOfVertex_val i
    _ = ((r.indices i).val + p.offset.val) % p.fan.rays.size := by
      rw [p.rayOfVertex_val, Nat.add_mod_mod, Boundary.History.Rotation.indices, Fin.cycleIndices_apply]
      simp only [Fin.val_add, finCongr_apply, Fin.val_cast]
      have modulo := congrArg (fun n : ℕ => (i.val + r.origin.val) % n) p.cycle_length
      rw [modulo, Nat.mod_add_mod, Nat.add_assoc]
    _ = _ := (p.rayOfVertex_val _).symm

/-- A rotation by a valid minimal index succeeds on every checked presentation. -/
theorem rotateBoundary_succeeds (source : CoordinateData) (shift : Fin source.shape.n) :
    ∃ action, source.shape.rotateBoundary shift = .ok action ∧ action.source = source := by
  let p := source.shape
  have := shift.neZero
  obtain ⟨r, replayed⟩ := Option.isSome_iff_exists.mp (p.history.rotate_isSome shift)
  let q := p.rotatedPresentation r
  let marker : BoundaryMarking p.n := ⟨.preserving, shift⟩
  let rename := Boundary.History.rotateId shift
  have minimal (j : Fin p.n) : rename j.val = (marker.vertices.symm j).val := by
    have inverse : marker.vertices.symm j = j - shift := marker.vertices.symm_apply_eq.mpr (by
      rw [show marker.vertices (j - shift) = j - shift + shift from BoundaryMarking.vertices_preserving _ _]
      exact (sub_add_cancel j shift).symm)
    rw [inverse]
    change Boundary.History.rotateId shift j.val = _
    exact Boundary.History.rotateId_lt shift j.isLt
  have history : List.Forall₂ (fun a b => rename a.insertedId = b.insertedId ∧
      ∀ i, a.expectedIntersection i = b.expectedIntersection (rename i))
      p.history.reverseInsertions q.history.reverseInsertions := by
    change List.Forall₂ _ p.history.reverseInsertions r.history.reverseInsertions
    rw [r.reverseInsertions_eq, List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    dsimp only
    refine ⟨?_, fun i => ?_⟩
    · change Boundary.History.rotateId shift a.insertedId = a.insertedId
      exact Boundary.History.rotateId_ge shift (p.history.reverseInsertions_id_ge ha)
    · simp only [Boundary.Insertion.expectedIntersection]
      change (if i = a.tailId then (1 : ℤ) else 0) + (if i = a.headId then 1 else 0) =
        (if rename i = rename a.tailId then 1 else 0) + (if rename i = rename a.headId then 1 else 0)
      simp only [rename.injective.eq_iff]
  let L : q.LatticeCoordinates ≃ₗ[ℤ] p.LatticeCoordinates := LinearEquiv.refl ℤ _
  have boundary (i : Fin q.cycle.vertices.length) :
      L (q.boundaryClass (q.rayOfVertex i)) = p.boundaryClass (p.rayOfVertex (r.indices i)) :=
    congrArg p.boundaryClass (p.rotatedPresentation_rayOfVertex r i)
  obtain ⟨marked, weighted⟩ := boundaryData_of_reindex L rename r.indices r.vertices_at boundary
  obtain ⟨result, checked, sourceEq⟩ := ValidInput.validateMarkedStep_of_reindexing (q := q) source rfl marker L
    (fun _ _ => rfl) rfl rename minimal history marked weighted rfl
  refine ⟨result, ?_, sourceEq⟩
  unfold rotateBoundary
  rw [replayed]
  exact congrArg (fun out => out.mapError EquivalenceError.invalidPullback) checked

/-- The usual reflection checker accepts the reflected presentation of every valid source. -/
theorem reverseOrientation_succeeds (source : CoordinateData) :
    ∃ action, source.shape.reverseOrientation = .ok action ∧ action.source = source := by
  unfold reverseOrientation
  split
  · rename_i err h
    rw [Fan.validate_complete source.shape.reflectedRays_smooth] at h
    cases h
  · rename_i f h
    have rays := Fan.validate_rays h
    have size : source.shape.fan.rays.size = f.rays.size :=
      ((congrArg Array.size rays).trans Array.size_ofFn).symm
    obtain ⟨action, checked, same⟩ := validateReflectedPresentation source f size rays
    exact ⟨action, congrArg (fun out => out.mapError EquivalenceError.invalidPullback) checked, same⟩

/-- Reflection reverses the boundary at its marked origin. -/
theorem reverseOrientation_marking {p : PresentationShape} {result : ValidInput}
    (checked : p.reverseOrientation = .ok result) :
    HEq result.marking (⟨.reversing, ⟨0, p.history.base_pos⟩⟩ : BoundaryMarking p.n) := by
  dsimp only [reverseOrientation] at checked
  split at checked
  · rename_i error failed
    rw [Fan.validate_complete p.reflectedRays_smooth] at failed
    cases failed
  · exact (ValidInput.validateMarkedStep_spec (except_of_mapError_ok checked)).marking_eq

/-- Reversing the boundary again undoes the checked reflection, including its lattice action. -/
theorem reverseOrientation_inverse {p : PresentationShape} {result : ValidInput}
    (checked : p.reverseOrientation = .ok result) :
    result.target.shape.reverseOrientation = .ok result.symm := by
  unfold reverseOrientation at checked
  split at checked
  · rename_i error failed
    rw [Fan.validate_complete p.reflectedRays_smooth] at failed
    cases failed
  · rename_i f valid
    have := p.offset.neZero
    let size : p.fan.rays.size = f.rays.size :=
      ((congrArg Array.size (Fan.validate_rays valid)).trans Array.size_ofFn).symm
    let q := p.reflectedPresentation f size
    let index := p.reflectedGeneratorIndex f size
    let e := Fin.reflectIndices size
    let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
    let marker : BoundaryMarking p.n := ⟨.reversing, ⟨0, p.history.base_pos⟩⟩
    let pullback : q.LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates := Fan.reindexCoordinates index
    let undo : p.LatticeCoordinates →ₗ[ℤ] q.LatticeCoordinates := Fan.reindexCoordinates index.symm
    have tested : ValidInput.validateMarkedStep p q rfl marker pullback = .ok result :=
      except_of_mapError_ok checked
    let spec := ValidInput.validateMarkedStep_spec tested
    have hp : result.symm.target.shape = p :=
      (congrArg CoordinateData.shape result.symm_target).trans spec.source_shape
    have hq : result.symm.source.shape = q :=
      (congrArg CoordinateData.shape result.symm_source).trans spec.target_shape
    have same : HEq result.symm.marking marker := by
      have h := result.symm_marking (congrArg PresentationShape.n spec.source_shape) spec.marking_eq
      simpa only [marker, BoundaryMarking.symm_reversing] using h
    have onRays (j : Fin f.rays.size) : p.fan.rays[e.symm j] = reflectRay f.rays[j] := by
      have h := p.reflectedRays_at size (Fan.validate_rays valid) (e.symm j)
      change f.rays[e (e.symm j)] = _ at h
      have idx := congrArg (fun i : Fin f.rays.size => f.rays[i]) (e.apply_symm_apply j).symm
      have flipped := congrArg reflectRay (idx.trans h)
      simpa [reflectRay] using flipped.symm
    have kills (m : ℤ × ℤ) : q.fan.reduce q.labels.size
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) index.symm) (p.fan.characterRelations p.labels.size m)) = 0 := by
      change f.reduce q.labels.size
        ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.symm.sumCongr labels).symm)
          (p.fan.characterRelations p.labels.size m)) = 0
      have h := reindex_reflected_character e.symm labels.symm onRays m
      simp only [Equiv.symm_symm] at h
      rw [Equiv.sumCongr_symm, Equiv.symm_symm, h, Fan.reduce_character]
    have reverse : ValidInput.validateMarkedStep q p rfl marker undo = .ok result.symm := by
      apply result.symm.validateMarkedStep_eq_ok hq hp rfl same
      intro x
      rw [CoordinateData.contracted_cast_of_eq result.symm_target spec.source_shape,
        CoordinateData.contracted_cast_of_eq result.symm_source spec.target_shape,
        ValidInput.symm_pullbackEquiv]
      have h := spec.action (result.pullbackEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      rw [← h]
      exact Fan.reindexCoordinates_symm_apply index kills _
    let back := q.reflectedPresentation p.fan size.symm
    have restore (b : PresentationShape) (shape : b = p) (count : b.n = q.n)
        (permutation : (Fin b.fan.rays.size ⊕ Fin b.labels.size) ≃ (Fin q.fan.rays.size ⊕ Fin q.labels.size))
        (agrees : HEq permutation index.symm) :
        ValidInput.validateMarkedStep q b count ⟨.reversing, ⟨0, q.history.base_pos⟩⟩
          (Fan.reindexCoordinates permutation) = .ok result.symm := by
      subst b
      rw [eq_of_heq agrees]
      exact reverse
    have succeeds : Fan.validate q.reflectedRays = .ok p.fan := by
      rw [p.reflectedRays_twice size (Fan.validate_rays valid)]
      exact Fan.validate_complete p.fan.smoothCycle
    rw [spec.target_shape]
    unfold reverseOrientation
    split
    · rename_i error failed
      rw [succeeds] at failed
      contradiction
    · rename_i b found
      have eq := Except.ok.inj (found.symm.trans succeeds)
      subst b
      exact congrArg (fun check => check.mapError EquivalenceError.invalidPullback)
        (restore back (p.reflectedPresentation_twice f size) rfl _ (p.reflectedGeneratorIndex_twice f size))

/-- A boundary rotation preserves the direction and records the requested shift. -/
theorem rotateBoundary_marking {p : PresentationShape} {shift : Fin p.n} {result : ValidInput}
    (checked : p.rotateBoundary shift = .ok result) :
    HEq result.marking (⟨.preserving, shift⟩ : BoundaryMarking p.n) := by
  dsimp only [rotateBoundary] at checked
  split at checked
  · exact (ValidInput.validateMarkedStep_spec (except_of_mapError_ok checked)).marking_eq
  · cases checked

private theorem rotatedPresentation_inverse (p : PresentationShape) {shift backShift : Fin p.n}
    (r : Boundary.History.Rotation p.history shift) (back : Boundary.History.Rotation r.history backShift)
    (restored : (⟨back.cycle, back.history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) =
      ⟨p.cycle, p.history⟩)
    (closed : (r.origin.val + back.origin.val) % p.cycle.vertices.length = 0) :
    (p.rotatedPresentation r).rotatedPresentation back = p := by
  let q := p.rotatedPresentation r
  have offset : q.rayOfVertex back.origin = p.offset := by
    apply Fin.ext
    have wrapped : (r.origin.val + back.origin.val) % p.fan.rays.size = 0 :=
      (congrArg (fun n : ℕ => (r.origin.val + back.origin.val) % n) p.cycle_length.symm).trans closed
    calc
      _ = (back.origin.val + (p.rayOfVertex r.origin).val) % p.fan.rays.size :=
        q.rayOfVertex_val back.origin
      _ = p.offset.val := by
        rw [p.rayOfVertex_val, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm back.origin.val r.origin.val,
          ← Nat.mod_add_mod, wrapped, Nat.zero_add, Nat.mod_eq_of_lt p.offset.isLt]
  change (⟨p.fan, p.labels, p.n, back.cycle, back.history, _, q.rayOfVertex back.origin⟩ : PresentationShape) = p
  rw [offset]
  exact eq_of_restored_history p back.history _ restored

/-- A checked boundary rotation is inverted by the opposite shift in the ordinary interpreter. -/
theorem rotateBoundary_inverse {p : PresentationShape} {shift : Fin p.n} {result : ValidInput}
    (checked : p.rotateBoundary shift = .ok result) :
    haveI := shift.neZero
    ∃ undo : Fin result.target.shape.n, undo.val = (-shift).val ∧
      result.target.shape.rotateBoundary undo = .ok result.symm := by
  have := shift.neZero
  unfold rotateBoundary at checked
  cases decoded : p.history.rotate shift with
  | none =>
    rw [decoded] at checked
    contradiction
  | some r =>
    rw [decoded] at checked
    let q := p.rotatedPresentation r
    have tested : (ValidInput.validateMarkedStep p q rfl (⟨.preserving, shift⟩ : BoundaryMarking p.n)
        LinearMap.id) = .ok result := except_of_mapError_ok checked
    let spec := ValidInput.validateMarkedStep_spec tested
    let undo : Fin result.target.shape.n := finCongr (congrArg PresentationShape.n spec.target_shape).symm (-shift)
    have opposite : HEq result.symm.marking (⟨.preserving, -shift⟩ : BoundaryMarking q.n) := by
      have marking := result.symm_marking (congrArg PresentationShape.n spec.source_shape) spec.marking_eq
      rw [BoundaryMarking.symm_preserving] at marking
      exact marking
    have hs : result.symm.source.shape = q := (congrArg CoordinateData.shape result.symm_source).trans spec.target_shape
    have ht : result.symm.target.shape = p := (congrArg CoordinateData.shape result.symm_target).trans spec.source_shape
    have inverse : ValidInput.validateMarkedStep q p rfl ⟨.preserving, -shift⟩ LinearMap.id =
        .ok result.symm := by
      apply result.symm.validateMarkedStep_eq_ok hs ht rfl opposite
      intro x
      rw [CoordinateData.contracted_cast_of_eq result.symm_target spec.source_shape,
        CoordinateData.contracted_cast_of_eq result.symm_source spec.target_shape,
        ValidInput.symm_pullbackEquiv]
      have h := spec.action (result.pullbackEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    obtain ⟨back, replayed, restored, closed⟩ := r.rotate_neg
    have restoreShape := rotatedPresentation_inverse p r back restored closed
    have restoreOffset : q.rayOfVertex back.origin = p.offset :=
      Fin.ext (congrArg (fun shape : PresentationShape => shape.offset.val) restoreShape)
    have restoreCheck {cycle : Boundary.Cycle p.n} (history : Boundary.History p.n cycle)
        (size : cycle.vertices.length = p.fan.rays.size) (offset : Fin p.fan.rays.size)
        (same : (⟨cycle, history⟩ : Σ c : Boundary.Cycle p.n, Boundary.History p.n c) = ⟨p.cycle, p.history⟩)
        (origin : offset = p.offset) :
        ValidInput.validateMarkedStep q ⟨p.fan, p.labels, p.n, cycle, history, size, offset⟩
          rfl ⟨.preserving, -shift⟩ LinearMap.id = .ok result.symm := by
      obtain ⟨sameCycle, sameHistory⟩ := Sigma.mk.inj_iff.mp same
      subst cycle
      have exactHistory := eq_of_heq sameHistory
      subst history offset
      exact inverse
    have reverse : q.rotateBoundary (-shift) = .ok result.symm := by
      unfold rotateBoundary
      rw [show q.history.rotate (-shift) = some back from replayed]
      exact congrArg (fun checked => checked.mapError EquivalenceError.invalidPullback)
        (restoreCheck back.history _ (q.rayOfVertex back.origin) restored restoreOffset)
    refine ⟨undo, rfl, ?_⟩
    have transport (shape : PresentationShape) (eq : shape = q) :
        shape.rotateBoundary (finCongr (congrArg PresentationShape.n eq).symm (-shift)) =
          q.rotateBoundary (-shift) := by
      subst shape
      rfl
    exact (transport result.target.shape spec.target_shape).trans reverse

end ClusterFactorization.PresentationShape
