/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Combinatorics.Graph.Cycle.Erasure
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Presentation.Contraction
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Basic

import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
import Mathlib.Data.List.Rotate

/-! # The finite presentation associated to the challenge's contraction list -/

public section

namespace QPainleveChallenge.Toric

open ClusterFactorization

variable {r : ℕ} [NeZero r] {u : ZMod r → ℤ × ℤ}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : I → ZMod r}
variable {c : List (ZMod r)}

omit [NeZero r] in
private theorem all_rays_length : (remaining ([] : List (ZMod r))).length = r := by
  rw [remaining_eq_filter]
  simp

omit [NeZero r] in
private theorem all_rays_getElem? (i : ℕ) (hi : i < r) :
    (remaining ([] : List (ZMod r)))[i]? = some (i : ZMod r) := by
  rw [remaining_eq_filter]
  simp only [List.not_mem_nil, not_false_eq_true, decide_true, List.filter_true]
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, List.getElem_finRange]
  rfl

private theorem rotated_rays_head (a : ZMod r) :
    ((remaining ([] : List (ZMod r))).rotate a.val).head? = some a := by
  rw [List.head?_rotate (by simpa only [all_rays_length] using a.val_lt), all_rays_getElem? _ a.val_lt,
    ZMod.natCast_zmod_val]

/-- Filtering the cyclic ray enumeration from its first surviving vertex gives
the remaining list in the original numbering. -/
theorem IsContraction.filter_rotated_rays (hc : IsContraction u ρ c) :
    (((remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val).filter (· ∉ c)) = remaining c := by
  let start := hc.firstRemaining
  let rays := remaining ([] : List (ZMod r))
  let keep (j : ZMod r) := decide (j ∉ c)
  have filtered : rays.filter keep = remaining c := by
    simp [rays, keep, remaining_eq_filter]
  have find : rays.find? keep = some start := by
    rw [← List.head?_filter, filtered]
    exact hc.head?_remaining
  obtain ⟨_, before, after, ordered, erased⟩ := List.find?_eq_some_iff_append.mp find
  have length : before.length < r := by
    have count := congrArg List.length ordered
    simp only [rays, all_rays_length, List.length_append, List.length_cons] at count
    omega
  have lookup : rays[before.length]? = some start := by
    rw [ordered, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have position : start.val = before.length := by
    have value := Option.some.inj (lookup.symm.trans (all_rays_getElem? _ length))
    exact (congrArg ZMod.val value).trans (ZMod.val_natCast_of_lt length)
  have noSurvivors : before.filter keep = [] := by
    refine List.filter_eq_nil_iff.mpr (fun j hj => ?_)
    have failed := erased j hj
    cases value : keep j <;> simp [value] at failed ⊢
  change (rays.rotate start.val).filter keep = remaining c
  rw [position, List.rotate_eq_drop_append_take (by simpa only [rays, all_rays_length] using length.le),
    ordered, List.drop_left, List.take_left, List.filter_append, noSurvivors, List.append_nil]
  rw [← filtered, ordered, List.filter_append, noSurvivors, List.nil_append]

private theorem rotated_rays_cons (a : ZMod r) :
    a :: ((remaining ([] : List (ZMod r))).rotate a.val).tail =
      (remaining ([] : List (ZMod r))).rotate a.val :=
  List.cons_head?_tail (by simp only [rotated_rays_head, Option.mem_some_iff])

private theorem rotated_rays_tail_length (a : ZMod r) :
    ((remaining ([] : List (ZMod r))).rotate a.val).tail.length + 1 = r := by
  simpa only [List.length_cons, List.length_rotate, all_rays_length] using
    congrArg List.length (rotated_rays_cons a)

private theorem IsContraction.subset_rotated_tail (hc : IsContraction u ρ c) :
    c ⊆ ((remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val).tail := by
  intro j hj
  have all : j ∈ (remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val :=
    (List.rotate_perm ..).mem_iff.mpr (mem_remaining.mpr (by simp))
  rw [← rotated_rays_cons hc.firstRemaining, List.mem_cons] at all
  exact all.resolve_left (fun same => hc.firstRemaining_not_mem (same ▸ hj))

/-- The contraction list determines a decorated fan with a directed boundary history.
The common start is the first surviving residue of the original statement. -/
def IsContraction.toPresentation (hc : IsContraction u ρ c) (hu : IsSmoothCompleteFan u)
    {n : ℕ} (e : Fin n ≃ I) : PresentationShape :=
  let start := hc.firstRemaining
  let vertices := (remaining ([] : List (ZMod r))).rotate start.val
  let tail_size := rotated_rays_tail_length start
  let result := Boundary.History.ofTailErasures hc.remaining_pos c vertices.tail hc.nodup
    hc.subset_rotated_tail (tail_size.trans (remaining_length hc.nodup).symm)
  {
    fan := hu.toFan
    labels := Array.ofFn (fun i : Fin n => hu.rayIndex.symm (ρ (e i)))
    n := (remaining c).length
    cycle := result.val.1
    history := result.val.2
    cycle_length := result.property.trans (tail_size.trans hu.toFan_size.symm)
    offset := hu.rayIndex.symm start }

@[simp] theorem IsContraction.toPresentation_fan (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) : (hc.toPresentation hu e).fan = hu.toFan :=
  (rfl)

@[simp] theorem IsContraction.toPresentation_n (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) : (hc.toPresentation hu e).n = (remaining c).length :=
  (rfl)

@[simp] theorem IsContraction.toPresentation_labelCount (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) : (hc.toPresentation hu e).labels.size = n :=
  (Array.size_ofFn)

/-- The labels of the finite presentation numbered by their original names. -/
def IsContraction.labelIndex (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) : Fin (hc.toPresentation hu e).labels.size ≃ I :=
  (finCongr (hc.toPresentation_labelCount hu e)).trans e

/-- The ray positions of the finite presentation in the original residue numbering. -/
def IsContraction.rayIndex (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) :
    Fin (hc.toPresentation hu e).fan.rays.size ≃ ZMod r :=
  (finCongr (congrArg (fun f : Fan => f.rays.size) (hc.toPresentation_fan hu e))).trans hu.rayIndex

@[simp] theorem IsContraction.toPresentation_label (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) (i : Fin (hc.toPresentation hu e).labels.size) :
    hc.rayIndex hu e (hc.toPresentation hu e).labels[i] = ρ (hc.labelIndex hu e i) := by
  have entry := Array.getElem_ofFn (f := fun k : Fin n => hu.rayIndex.symm (ρ (e k))) i.isLt
  exact (congrArg hu.rayIndex entry).trans (hu.rayIndex.apply_symm_apply _)

/-- Identify the original auxiliary quotient with the finite presentation's coordinates. -/
noncomputable def IsContraction.auxiliaryEquiv (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) :
    PicBlowup u I ≃ₗ[ℤ] (hc.toPresentation hu e).LatticeCoordinates :=
  hu.picBlowupEquiv (hc.labelIndex hu e)

theorem IsContraction.auxiliaryEquiv_pairing (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) (x y : PicBlowup u I) :
    let p := hc.toPresentation hu e
    picBlowupForm u hu x y =
      (p.fan.gram p.labels.size).toBilin' (hc.auxiliaryEquiv hu e x) (hc.auxiliaryEquiv hu e y) :=
  hu.picBlowupEquiv_pairing (hc.labelIndex hu e) x y

theorem IsContraction.auxiliaryEquiv_boundaryClass (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) (j : Fin (hc.toPresentation hu e).fan.rays.size) :
    hc.auxiliaryEquiv hu e (Submodule.Quotient.mk (blowupBoundary ρ (hc.rayIndex hu e j))) =
      (hc.toPresentation hu e).boundaryClass j := by
  let p := hc.toPresentation hu e
  let v := blowupBoundary ρ (hc.rayIndex hu e j)
  have lift : hu.generators (hc.labelIndex hu e) v = p.boundaryCoefficients j := by
    funext k
    rcases k with k | k
    · simp only [hu.generators_apply, hu.generatorIndex_inl, v, blowupBoundary_inl]
      let k' : Fin (hc.toPresentation hu e).fan.rays.size := k
      change (Pi.single (hc.rayIndex hu e j) 1 : ZMod r → ℤ) (hc.rayIndex hu e k') =
        p.boundaryCoefficients j (.inl k')
      rw [Pi.single_apply]
      have same : hc.rayIndex hu e k' = hc.rayIndex hu e j ↔ k' = j :=
        (hc.rayIndex hu e).injective.eq_iff
      refine (if_congr same rfl rfl).trans ?_
      have coeff := p.boundaryCoefficients_inl j k'
      simpa only [Pi.single_apply] using coeff.symm
    · simp only [hu.generators_apply, hu.generatorIndex_inr, v, blowupBoundary_inr,
        ← hc.toPresentation_label hu e k,
        (hc.rayIndex hu e).injective.eq_iff]
      exact (p.boundaryCoefficients_inr j k).symm
  exact (hu.picBlowupEquiv_mk (hc.labelIndex hu e) v).trans
    ((congrArg (hu.toFan.reduce _) lift).trans (p.boundaryClass_eq_reduce j).symm)

@[simp] theorem IsContraction.rayIndex_val (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I)
    (i : Fin (hc.toPresentation hu e).fan.rays.size) : (hc.rayIndex hu e i).val = i.val := by
  simp only [IsContraction.rayIndex, Equiv.trans_apply, hu.rayIndex_val, finCongr_apply, Fin.val_cast]

@[simp] theorem IsContraction.toPresentation_offset_val (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) :
    (hc.toPresentation hu e).offset.val = hc.firstRemaining.val := by
  change (hu.rayIndex.symm hc.firstRemaining).val = hc.firstRemaining.val
  have h := hu.rayIndex_val (hu.rayIndex.symm hc.firstRemaining)
  rw [hu.rayIndex.apply_symm_apply] at h
  exact h.symm

/-- Each boundary position of the finite presentation has the corresponding original
residue in the cyclic ray enumeration starting at the first surviving component. -/
theorem IsContraction.toPresentation_rayOfVertex (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I)
    (i : Fin (hc.toPresentation hu e).cycle.vertices.length) :
    ((remaining ([] : List (ZMod r))).rotate hc.firstRemaining.val)[i.val]? =
      some (hc.rayIndex hu e ((hc.toPresentation hu e).rayOfVertex i)) := by
  let p := hc.toPresentation hu e
  have size : (hc.toPresentation hu e).fan.rays.size = r := (congrArg (fun f : Fan => f.rays.size)
    (hc.toPresentation_fan hu e)).trans hu.toFan_size
  have hi : i.val < r := i.isLt.trans_eq (p.cycle_length.trans size)
  rw [List.getElem?_rotate (by simpa only [all_rays_length] using hi), all_rays_length]
  have small : (i.val + hc.firstRemaining.val) % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [all_rays_getElem? _ small]
  apply congrArg some
  apply ZMod.val_injective
  simp only [ZMod.val_natCast_of_lt small, hc.rayIndex_val, PresentationShape.rayOfVertex_val,
    hc.toPresentation_offset_val, size]

/-- The native history records exactly the original contraction labels in their given order. -/
theorem IsContraction.toPresentation_reverseInsertions (hc : IsContraction u ρ c)
    (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I) :
    let p := hc.toPresentation hu e
    List.Forall₂ (fun step label => ∃ i : Fin p.cycle.vertices.length,
      (p.cycle.vertices.get i).id = step.insertedId ∧ hc.rayIndex hu e (p.rayOfVertex i) = label)
      p.history.reverseInsertions c := by
  let start := hc.firstRemaining
  let vertices := (remaining ([] : List (ZMod r))).rotate start.val
  let p := hc.toPresentation hu e
  have listNames := Boundary.History.ofTailErasures_labels hc.remaining_pos start c vertices.tail hc.nodup
    hc.subset_rotated_tail ((rotated_rays_tail_length start).trans (remaining_length hc.nodup).symm)
  refine List.Forall₂.imp (fun step label named => ?_) listNames
  obtain ⟨i, identity, name⟩ := named
  let j : Fin p.cycle.vertices.length := i
  refine ⟨j, identity, ?_⟩
  have found : vertices[j.val]? = some label := by
    have equals : start :: vertices.tail = vertices := rotated_rays_cons start
    rw [← equals]
    exact name
  exact Option.some.inj ((hc.toPresentation_rayOfVertex hu e j).symm.trans found)

open ClusterFactorization.Boundary in
/-- The initial strict boundary meets according to its directed ray cycle,
in the numbering of the reconstructed presentation. -/
theorem IsContraction.blowupBoundary_pairing {ρ : I → ZMod r} {c : List (ZMod r)}
    (hc : IsContraction u ρ c) (hu : IsSmoothCompleteFan u) {n : ℕ} (e : Fin n ≃ I)
    {i j : Fin (hc.toPresentation hu e).cycle.vertices.length} (different : i ≠ j) :
    let p := hc.toPresentation hu e
    let name := p.rayOfVertex.trans (hc.rayIndex hu e)
    form₀ u I (blowupBoundary ρ (name i)) (blowupBoundary ρ (name j)) =
      cyclePairing p.cycle.vertices.length i j := by
  let p := hc.toPresentation hu e
  let a := p.rayOfVertex
  let name := a.trans (hc.rayIndex hu e)
  let x := blowupBoundary ρ (name i)
  let y := blowupBoundary ρ (name j)
  have paired :
      form₀ u I x y = (p.fan.gram p.labels.size).toBilin'
        (hc.auxiliaryEquiv hu e (Submodule.Quotient.mk x)) (hc.auxiliaryEquiv hu e (Submodule.Quotient.mk y)) := by
    have exactPairing := hc.auxiliaryEquiv_pairing hu e
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [picBlowupForm_mk_mk] at exactPairing
    exact exactPairing
  change form₀ u I x y = cyclePairing p.cycle.vertices.length i j
  rw [paired]
  have hx : hc.auxiliaryEquiv hu e (Submodule.Quotient.mk x) = p.boundaryClass (a i) :=
    hc.auxiliaryEquiv_boundaryClass hu e (a i)
  have hy : hc.auxiliaryEquiv hu e (Submodule.Quotient.mk y) = p.boundaryClass (a j) :=
    hc.auxiliaryEquiv_boundaryClass hu e (a j)
  rw [hx, hy]
  have distinct : a i ≠ a j := fun h => different (a.injective h)
  have old : (p.fan.gram p.labels.size).toBilin' (p.boundaryClass (a i)) (p.boundaryClass (a j)) =
      cyclePairing p.fan.rays.size (a i) (a j) := by
    rw [p.boundaryClass_pairing_ne distinct, cyclePairing, ite_eq_right distinct.symm, sub_zero]
  have successor (k : Fin p.cycle.vertices.length) :
      a (finRotate _ k) = finRotate _ (a k) := p.rayOfVertex_succ k
  rw [old, cyclePairing_ne distinct, cyclePairing_ne different]
  simp only [← successor, a.injective.eq_iff]
  rfl

end QPainleveChallenge.Toric
