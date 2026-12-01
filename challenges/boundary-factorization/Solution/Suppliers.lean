/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization
import all ClusterFactorization.Algebra.Cluster.Factorization.Move.Equivalences
import all ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Presentation
import all ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Basic
import all ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Basic
import all ClusterFactorization.Algebra.Cluster.Factorization.Move.History
import all ClusterFactorization.Algebra.Cluster.Factorization.Move.Replay
import ClusterFactorization.Combinatorics.Graph.Cycle.Erasure
import all ClusterFactorization.Geometry.Toric.Algebraic.Fan.Marked.Contraction

/-!
# Replay formulas used by the challenge solution

These lemmas recover the exact ray and generator formulas of checked library moves.
The adapters stay local to the solution because they access the library implementation.
-/

public section

namespace BoundaryFactorizationSolution
open ClusterFactorization ClusterFactorization.Boundary

theorem starProjection_toricLift (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (u : Fin p.fan.rays.size) :
    let q := p.starSubdivide edge
    let j := p.rayOfVertex edge
    p.starProjection edge (q.fan.toricBoundary q.labels.size (p.fan.starSubdivideLift j u)) =
      p.fan.toricBoundary p.labels.size u := by
  let j := p.rayOfVertex edge
  let q := p.starSubdivide edge
  let f := p.fan.starSubdivide j
  let e := PresentationShape.reindexLabels f (p.starSubdivide_labelCount edge)
  let x := p.fan.toricBoundary p.labels.size u
  let corner := -p.fan.starEndpointCoefficient j u
  let lift := p.fan.starSubdivideLift j u
  have split : p.starSplitting edge (x, corner) = f.toricBoundary q.labels.size lift := by
    apply e.injective
    change e (e.symm (p.fan.starCoordinatesEquiv j p.labels.size (x, corner))) =
      e (f.toricBoundary q.labels.size lift)
    rw [e.apply_symm_apply, PresentationShape.reindexLabels_toric]
    exact p.fan.starCoordinatesEquiv_strictToricBoundary j u p.labels.size
  change p.starProjection edge (f.toricBoundary q.labels.size lift) = x
  rw [← split, PresentationShape.starProjection_starSplitting]

/-- The toric generator of the new corner vanishes under the star projection. -/
theorem starProjection_toricInserted (p : PresentationShape) (edge : Fin p.cycle.vertices.length) :
    let q := p.starSubdivide edge
    let j := p.rayOfVertex edge
    p.starProjection edge (q.fan.toricBoundary q.labels.size (p.fan.starSubdivideInserted j)) = 0 := by
  let j := p.rayOfVertex edge
  let q := p.starSubdivide edge
  let f := p.fan.starSubdivide j
  let e := PresentationShape.reindexLabels f (p.starSubdivide_labelCount edge)
  let corner := p.fan.starSubdivideInserted j
  have split : p.starSplitting edge (0, 1) = f.toricBoundary q.labels.size corner := by
    apply e.injective
    change e (e.symm (p.fan.starCoordinatesEquiv j p.labels.size (0, 1))) =
      e (f.toricBoundary q.labels.size corner)
    rw [e.apply_symm_apply, PresentationShape.reindexLabels_toric]
    exact p.fan.starCoordinatesEquiv_exceptional j p.labels.size
  change p.starProjection edge (f.toricBoundary q.labels.size corner) = 0
  rw [← split, PresentationShape.starProjection_starSplitting]

/-- Projection preserves the exceptional generator of each interior label. -/
theorem starProjection_exceptional (p : PresentationShape) (edge : Fin p.cycle.vertices.length)
    (i : Fin p.labels.size) :
    p.starProjection edge ((p.starSubdivide edge).exceptional
      (finCongr (p.starSubdivide_labelCount edge).symm i)) = p.exceptional i := by
  rw [← p.starSplitting_exceptional edge i, PresentationShape.starProjection_starSplitting]


theorem relabelStructural_recovers (S : ValidatedPresentation) (order : Array ℕ)
    (out : {a : StructuralInput // a.source = S}) (checked : PresentationShape.relabelStructural S order = .ok out) :
    ∃ (σ : Equiv.Perm (Fin S.shape.labels.size)),
      order = Array.ofFn (fun i => (σ i).val) ∧
      out = ⟨(PresentationShape.relabelStructuralStep S σ).input,
        (PresentationShape.relabelStructuralStep S σ).source_eq⟩ := by
  unfold PresentationShape.relabelStructural at checked
  cases decoded : S.shape.decodeLabelPermutation order with
  | error err => simp only [decoded, bind, Except.bind] at checked; cases checked
  | ok σ =>
    simp only [decoded, bind, Except.bind, pure, Except.pure] at checked
    refine ⟨σ, ?_, (Except.ok.inj checked).symm⟩
    unfold PresentationShape.decodeLabelPermutation at decoded
    split at decoded
    · rename_i size
      dsimp only at decoded
      split at decoded
      · split at decoded
        · simp only [pure, Except.pure] at decoded
          cases decoded
          apply Array.ext
          · simpa only [Array.size_ofFn] using size
          · intro i hi hj
            rw [Array.getElem_ofFn]
            rfl
        · cases decoded
      · cases decoded
    · cases decoded

theorem contractionRays_mem (p : PresentationShape) (i : Fin p.cycle.vertices.length) :
    p.fan.rays[p.rayOfVertex i] ∈ p.contractionRays ↔ p.n ≤ p.cycle.vertices[i].id := by
  rw [← History.mem_erasurePositions_iff, PresentationShape.contractionRays]
  constructor
  · intro hm
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hm
    have same := p.rayOfVertex.injective (p.fan.ray_index_injective eq)
    exact same ▸ hj
  · intro hm
    exact List.mem_map.mpr ⟨i, hm, rfl⟩

abbrev withHistory (p : PresentationShape) (c : Cycle p.n) (h : History p.n c)
    (len : c.vertices.length = p.cycle.vertices.length) : PresentationShape :=
  ⟨p.fan, p.labels, p.n, c, h, len.trans p.cycle_length, p.offset⟩

theorem reorderHistoryStructural_recovers (S : ValidatedPresentation) (steps : Array ℕ)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reorderHistoryStructural S steps = .ok out) :
    ∃ (c : Cycle S.shape.n) (h : History S.shape.n c)
      (len : c.vertices.length = S.shape.cycle.vertices.length),
      (withHistory S.shape c h len).contractionRays.Perm S.shape.contractionRays ∧
      ∃ (res : {a : StructuralInput // a.source = S ∧ a.target.shape = withHistory S.shape c h len}),
        StructuralInput.validateAuxiliaryMove S (withHistory S.shape c h len) rfl
          ⟨.preserving, ⟨0, S.shape.history.base_pos⟩⟩ LinearMap.id = .ok res ∧
        out = ⟨res.val, res.property.1⟩ := by
  let p := S.shape
  unfold PresentationShape.reorderHistoryStructural at checked
  cases decoded : p.decodeHistoryOrder steps with
  | error err => simp only [p, decoded, bind, Except.bind] at checked; cases checked
  | ok o =>
    change (do let order ← p.decodeHistoryOrder steps
               let result ← (StructuralInput.validateAuxiliaryMove S order.shape rfl
                 ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id).mapError .invalidStructure
               pure (⟨result.val, result.property.1⟩ : {a : StructuralInput // a.source = S})) = _ at checked
    simp only [decoded, bind, Except.bind] at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S o.shape rfl
        ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ LinearMap.id with
    | error err => simp only [checkedStep, Except.mapError] at checked; cases checked
    | ok res =>
      simp only [checkedStep, Except.mapError, pure, Except.pure] at checked
      refine ⟨o.cycle, o.history, o.length_eq, ?_, res, checkedStep, (Except.ok.inj checked).symm⟩
      apply List.perm_ext_iff_of_nodup o.shape.contractionRays_nodup p.contractionRays_nodup |>.mpr
      intro u
      rw [PresentationShape.contractionRays, PresentationShape.contractionRays]
      simp only [List.mem_map]
      constructor
      · rintro ⟨i, erased, rfl⟩
        refine ⟨finCongr o.length_eq i, ?_, ?_⟩
        · exact p.history.mem_erasurePositions_iff.mpr ((o.inserted_iff i).mp (o.history.mem_erasurePositions_iff.mp erased))
        · exact congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (o.rayOfVertex i).symm
      · rintro ⟨j, erased, rfl⟩
        let i := (finCongr o.length_eq).symm j
        have back : finCongr o.length_eq i = j := (finCongr o.length_eq).apply_symm_apply j
        refine ⟨i, ?_, ?_⟩
        · apply o.history.mem_erasurePositions_iff.mpr
          apply (o.inserted_iff i).mpr
          exact (congrArg (fun k : Fin p.cycle.vertices.length => p.cycle.vertices[k].id) back).symm ▸
            p.history.mem_erasurePositions_iff.mp erased
        · change p.fan.rays[o.shape.rayOfVertex i] = p.fan.rays[p.rayOfVertex j]
          exact congrArg (fun k : Fin p.fan.rays.size => p.fan.rays[k])
            ((o.rayOfVertex i).trans (congrArg p.rayOfVertex back))

abbrev boundaryRotation (p : PresentationShape) {shift : Fin p.n}
    (r : p.history.Rotation shift) : PresentationShape :=
  ⟨p.fan, p.labels, p.n, r.cycle, r.history, r.length_eq.trans p.cycle_length, p.rayOfVertex r.origin⟩

theorem boundaryRotation_ray (p : PresentationShape) {shift : Fin p.n}
    (r : p.history.Rotation shift) (j : Fin r.cycle.vertices.length) :
    (boundaryRotation p r).rayOfVertex j = p.rayOfVertex (r.indices j) :=
  p.rotatedPresentation_rayOfVertex r j

theorem rotateBoundaryStructural_recovers (S : ValidatedPresentation) (shift : Fin S.shape.n)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.rotateBoundaryStructural S shift = .ok out) :
    ∃ (r : S.shape.history.Rotation shift)
      (res : {a : StructuralInput // a.source = S ∧ a.target.shape = boundaryRotation S.shape r}),
        StructuralInput.validateAuxiliaryMove S (boundaryRotation S.shape r) rfl
          ⟨.preserving, shift⟩ LinearMap.id = .ok res ∧ out = ⟨res.val, res.property.1⟩ := by
  let p := S.shape
  unfold PresentationShape.rotateBoundaryStructural at checked
  cases rotated : p.history.rotate shift with
  | none => simp only [p, rotated] at checked; cases checked
  | some r =>
    simp only [p, rotated] at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S (p.rotatedPresentation r) rfl
        ⟨.preserving, shift⟩ LinearMap.id with
    | error err => simp only [p, checkedStep, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok res =>
      simp only [p, checkedStep, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      exact ⟨r, res, checkedStep, (Except.ok.inj checked).symm⟩

abbrev reflectRay (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)

abbrev reflectIndex (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) :
    Fin p.fan.rays.size ≃ Fin f.rays.size :=
  haveI := p.offset.neZero
  Fin.reflectIndices size

abbrev rayReflection (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) :
    PresentationShape :=
  let reflected := p.history.reflect
  ⟨f, p.labels.map (reflectIndex p f size), p.n, reflected.cycle, reflected.history,
    reflected.length_eq.trans (p.cycle_length.trans size), reflectIndex p f size p.offset⟩

abbrev reflectionPullback (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size) :
    (rayReflection p f size).LatticeCoordinates →ₗ[ℤ] p.LatticeCoordinates :=
  Fan.reindexCoordinates ((reflectIndex p f size).symm.sumCongr (finCongr Array.size_map))

theorem reflectIndex_val (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size)
    (i : Fin p.fan.rays.size) :
    (reflectIndex p f size i).val = if i.val = 0 then 0 else p.fan.rays.size - i.val := by
  let _ := p.offset.neZero
  let _ : NeZero f.rays.size := size ▸ p.offset.neZero
  change (Fin.reflectIndices size i).val = _
  rw [Fin.reflectIndices_apply, Fin.val_neg]
  simp only [finCongr_apply, Fin.val_cast]
  by_cases zero : i.val = 0
  · have z : i.cast size = 0 := Fin.ext zero
    rw [ite_eq_left zero, ite_eq_left z]
  · have z : i.cast size ≠ 0 := fun h => zero (congrArg Fin.val h)
    rw [ite_eq_right zero, ite_eq_right z]
    exact congrArg (· - i.val) size.symm

theorem rayReflection_vertex (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size)
    (i : Fin p.history.reflect.cycle.vertices.length) :
    (rayReflection p f size).rayOfVertex i = reflectIndex p f size (p.rayOfVertex (p.history.reflect.indices i)) := by
  let r := p.history.reflect
  let q := rayReflection p f size
  let _ := p.offset.neZero
  let _ : NeZero q.cycle.vertices.length := ⟨q.cycle.positive_length.ne'⟩
  exact Fin.reflectIndices_cycleIndices p.cycle_length q.cycle_length size r.length_eq p.offset i

theorem reverseOrientationStructural_recovers (S : ValidatedPresentation)
    (out : {a : StructuralInput // a.source = S})
    (checked : PresentationShape.reverseOrientationStructural S = .ok out) :
    ∃ (f : Fan) (size : S.shape.fan.rays.size = f.rays.size),
      (∀ i : Fin S.shape.fan.rays.size, f.rays[reflectIndex S.shape f size i] = reflectRay S.shape.fan.rays[i]) ∧
      ∃ (res : {a : StructuralInput // a.source = S ∧ a.target.shape = rayReflection S.shape f size}),
        StructuralInput.validateAuxiliaryMove S (rayReflection S.shape f size) rfl
          ⟨.reversing, ⟨0, S.shape.history.base_pos⟩⟩ (reflectionPullback S.shape f size) = .ok res ∧
        out = ⟨res.val, res.property.1⟩ := by
  let p := S.shape
  unfold PresentationShape.reverseOrientationStructural at checked
  dsimp only at checked
  split at checked
  · cases checked
  · rename_i f hf
    let size : p.fan.rays.size = f.rays.size := ((congrArg Array.size (Fan.validate_rays hf)).trans Array.size_ofFn).symm
    let q := rayReflection p f size
    let L := reflectionPullback p f size
    change (do let res ← (StructuralInput.validateAuxiliaryMove S q rfl
                  ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L).mapError PresentationShape.EquivalenceError.invalidStructure
               pure (⟨res.val, res.property.1⟩ : {a : StructuralInput // a.source = S})) = _ at checked
    cases checkedStep : StructuralInput.validateAuxiliaryMove S q rfl
        ⟨.reversing, ⟨0, p.history.base_pos⟩⟩ L with
    | error err => simp only [checkedStep, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok res =>
      simp only [checkedStep, Except.mapError, bind, Except.bind, pure, Except.pure] at checked
      exact ⟨f, size, p.reflectedRays_at size (Fan.validate_rays hf), res, checkedStep, (Except.ok.inj checked).symm⟩

theorem reflectionPullback_toric (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size)
    (onRays : ∀ i : Fin p.fan.rays.size, f.rays[reflectIndex p f size i] = reflectRay p.fan.rays[i])
    (i : Fin f.rays.size) :
    let q := rayReflection p f size
    reflectionPullback p f size (f.toricBoundary q.labels.size i) =
      p.fan.toricBoundary p.labels.size ((reflectIndex p f size).symm i) := by
  let q := rayReflection p f size
  let go := reflectIndex p f size
  let labels : Fin q.labels.size ≃ Fin p.labels.size := finCongr Array.size_map
  let e := go.symm.sumCongr labels
  have kill (m : ℤ × ℤ) : p.fan.reduce p.labels.size
      ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) e) (f.characterRelations q.labels.size m)) = 0 := by
    rw [PresentationShape.reindex_reflected_character go labels onRays, p.fan.reduce_character]
  change Fan.reindexCoordinates e (f.toricBoundary q.labels.size i) = _
  rw [Fan.toricBoundary_eq_reduce, Fan.reindexCoordinates_reduce e kill, Fan.reindexGenerators_single]
  exact (Fan.toricBoundary_eq_reduce _ _ _).symm

theorem reflectionPullback_label (p : PresentationShape) (f : Fan) (size : p.fan.rays.size = f.rays.size)
    (i : Fin (rayReflection p f size).labels.size) :
    reflectionPullback p f size ((rayReflection p f size).exceptional i) =
      p.exceptional (finCongr Array.size_map i) := by
  rw [show (rayReflection p f size).exceptional i = Pi.single (.inr i) 1 from rfl]
  rw [Fan.reindexCoordinates_single]
  exact p.fan.reduce_exceptional_unit _ _

theorem interpretStar_recovers (S : ValidatedPresentation) (u v : ℤ × ℤ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.star u v).interpretStructural S = .ok out) :
    ∃ (edge : Fin S.shape.cycle.vertices.length),
      S.shape.fan.rays[S.shape.rayOfVertex edge] = u ∧
      S.shape.fan.rays[S.shape.rayOfVertex (finRotate _ edge)] = v ∧
      out = ⟨(PresentationShape.starStructuralStep S edge).input,
        (PresentationShape.starStructuralStep S edge).source_eq⟩ := by
  let p := S.shape
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i edge found
    have test := List.find?_some found
    change (p.fan.rays[p.rayOfVertex edge] == u && p.fan.rays[p.rayOfVertex (finRotate _ edge)] == v) = true at test
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨edge, eq_of_beq a, eq_of_beq b, (Except.ok.inj checked).symm⟩
  · cases checked

theorem interpretUnstar_recovers (S : ValidatedPresentation) (u : ℤ × ℤ)
    (out : {a : StructuralInput // a.source = S}) (checked : (Move.unstar u).interpretStructural S = .ok out) :
    ∃ (i : Fin S.shape.fan.rays.size) (r : S.shape.UnstarResult i),
      S.shape.fan.rays[i] = u ∧ S.shape.unstarSubdivide i = .ok r ∧
      ∃ (res : {a : StructuralInput // a.source = S ∧ a.target.shape = r.shape}),
        StructuralInput.validateAuxiliaryMove S r.shape r.n_eq
          ⟨.preserving, ⟨0, S.shape.history.base_pos⟩⟩ r.inclusion = .ok res ∧ out = ⟨res.val, res.property.1⟩ := by
  let p := S.shape
  unfold Move.interpretStructural at checked
  dsimp only at checked
  split at checked
  · rename_i i found
    have test := List.find?_some found
    have ray : p.fan.rays[i] = u := eq_of_beq test
    cases unstar : p.unstarSubdivide i with
    | error err => simp only [p, unstar, Except.mapError, bind, Except.bind] at checked; cases checked
    | ok r =>
      simp only [p, unstar, Except.mapError, bind, Except.bind] at checked
      cases seen : StructuralInput.validateAuxiliaryMove S r.shape r.n_eq
          ⟨.preserving, ⟨0, p.history.base_pos⟩⟩ r.inclusion with
      | error err => simp only [p, seen] at checked; cases checked
      | ok res =>
        simp only [p, seen, pure, Except.pure] at checked
        exact ⟨i, r, ray, unstar, res, seen, (Except.ok.inj checked).symm⟩
  · cases checked

def unstarLift {p : PresentationShape} {i : Fin p.fan.rays.size} (r : p.UnstarResult i) :
    Fin r.shape.fan.rays.size → Fin p.fan.rays.size :=
  let size : r.shape.fan.rays.size + 1 = p.fan.rays.size := by
    have h := Fan.unstarSubdivide_size r.fan_ok
    have := i.isLt
    omega
  fun j => finCongr size ((finCongr size.symm i).succAbove j)

theorem unstarLift_val {p : PresentationShape} {i : Fin p.fan.rays.size}
    (r : p.UnstarResult i) (j : Fin r.shape.fan.rays.size) :
    (unstarLift r j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold unstarLift
  simp only [finCongr_apply, Fin.val_cast]
  rw [Fin.succAbove]
  split <;> rename_i h
  · have h' : j.val < i.val := h
    rw [ite_eq_left h']
    rfl
  · have h' : ¬ j.val < i.val := h
    rw [ite_eq_right h']
    rfl

theorem unstarLift_ray {p : PresentationShape} {i : Fin p.fan.rays.size}
    (r : p.UnstarResult i) (j : Fin r.shape.fan.rays.size) :
    r.shape.fan.rays[j] = p.fan.rays[unstarLift r j] := by
  have erased := (Fan.unstarSubdivide_sound r.fan_ok).1
  have bound : j.val < (p.fan.rays.eraseIdx i.val).size := erased ▸ j.isLt
  have value : r.shape.fan.rays[j] = (p.fan.rays.eraseIdx i.val)[j.val]'bound :=
    getElem_congr erased rfl j.isLt
  rw [value, Array.getElem_eraseIdx i.isLt bound]
  have atOld := unstarLift_val r j
  split
  · rename_i lt
    rw [ite_eq_left lt] at atOld
    exact getElem_congr rfl atOld.symm _
  · rename_i ge
    rw [ite_eq_right ge] at atOld
    exact getElem_congr rfl atOld.symm _

private theorem unstarLift_index {p : PresentationShape} {i : Fin p.fan.rays.size}
    (r : p.UnstarResult i) (j : Fin p.fan.rays.size) (ne : j ≠ i) :
    unstarLift r (Fan.unstarSubdivideIndex i r.fan_ok j ne) = j := by
  unfold unstarLift Fan.unstarSubdivideIndex
  dsimp only
  apply Fin.ext
  exact congrArg (fun k : {k // k ≠ (finCongr _ i : Fin (r.shape.fan.rays.size + 1))} => k.val.val)
    ((finSuccAboveEquiv (finCongr _ i)).apply_symm_apply ⟨finCongr _ j, fun eq => ne ((finCongr _).injective eq)⟩)

theorem unstar_contracted {p : PresentationShape} {i : Fin p.fan.rays.size}
    {r : p.UnstarResult i} (checked : p.unstarSubdivide i = .ok r) :
    p.fan.rays[i] ∈ p.contractionRays := by
  obtain ⟨erased, _⟩ := PresentationShape.unstarSubdivide_erasure checked
  have id := p.history.erase_inserted_id erased
  have m := (contractionRays_mem p (p.rayOfVertex.symm i)).mpr id
  have eq := congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (p.rayOfVertex.apply_symm_apply i)
  exact eq ▸ m

theorem unstar_origin_and_labels {p : PresentationShape} {i : Fin p.fan.rays.size}
    {r : p.UnstarResult i} (checked : p.unstarSubdivide i = .ok r) :
    r.shape.fan.rays[r.shape.offset] = p.fan.rays[p.offset] ∧
    ∀ j : Fin r.shape.labels.size, r.shape.charge j = p.charge (finCongr r.labels_size j) := by
  have offset : p.offset ≠ i := by
    intro eq
    have mem := unstar_contracted checked
    have name := congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) eq
    exact p.origin_not_mem_contractionRays (name.symm ▸ mem)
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
              ((unstarLift_ray res _).trans
                (congrArg (fun j : Fin p.fan.rays.size => p.fan.rays[j]) (unstarLift_index res p.offset offset)))
          · intro j
            let idx := finCongr res.labels_size j
            have atLabel : res.shape.labels[j] = Fan.unstarSubdivideIndex i fanResult p.labels[idx] (avoids idx) :=
              Array.getElem_ofFn _
            exact (congrArg (fun k : Fin f.rays.size => f.rays[k]) atLabel).trans
              ((unstarLift_ray res _).trans
                (congrArg (fun k : Fin p.fan.rays.size => p.fan.rays[k]) (unstarLift_index res _ _)))
        · cases checked
  · cases checked

theorem unstar_basis {p : PresentationShape} {i : Fin p.fan.rays.size} (r : p.UnstarResult i)
    (j : r.shape.fan.RemainingRay) :
    r.inclusion (Pi.single (.inl j) 1) =
      p.fan.toricBoundary p.labels.size (unstarLift r j.val) +
        if unstarLift r j.val = (finRotate _).symm i ∨ unstarLift r j.val = finRotate _ i
        then p.fan.toricBoundary p.labels.size i else 0 := by
  unfold PresentationShape.UnstarResult.inclusion PresentationShape.unstarInclusion
  dsimp only
  rw [← LinearEquiv.piRing_apply (S := ℤ), LinearEquiv.apply_symm_apply]
  rfl

theorem unstar_label {p : PresentationShape} {i : Fin p.fan.rays.size} (r : p.UnstarResult i)
    (j : Fin r.shape.labels.size) :
    r.inclusion (r.shape.exceptional j) = p.exceptional (finCongr r.labels_size j) := by
  unfold PresentationShape.UnstarResult.inclusion PresentationShape.unstarInclusion
  dsimp only
  rw [show r.shape.exceptional j = Pi.single (.inr j) 1 from rfl]
  rw [← LinearEquiv.piRing_apply (S := ℤ), LinearEquiv.apply_symm_apply]

end BoundaryFactorizationSolution
