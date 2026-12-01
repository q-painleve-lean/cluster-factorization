/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Frame
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Intersection

import Mathlib.Tactic.LinearCombination

/-! # Transport in the auxiliary lattice under a change of fan frame -/

public section

namespace ClusterFactorization.Fan.FrameChange

open Matrix

private theorem wallDet_succ (f : Fan) (x : ℤ × ℤ) (i : Fin f.rays.size) :
    rayDet x f.rays[finRotate _ i] = f.wallCoefficient i * rayDet x f.rays[i] -
      rayDet x f.rays[(finRotate _).symm i] := by
  have h := congrArg (rayDet x) (f.wall i)
  rw [rayDet_add_right, rayDet_smul_right] at h
  omega

/-- An oriented cyclic ray identification preserving wall coefficients yields an integer frame. -/
def ofWallCoefficients {f g : Fan} (e : Fin f.rays.size ≃ Fin g.rays.size)
    (succ : ∀ i, e (finRotate _ i) = finRotate _ (e i))
    (wall : ∀ i, g.wallCoefficient (e i) = f.wallCoefficient i) : FrameChange f g := by
  refine ⟨e, succ, ?_⟩
  intro i j
  let turn : Fin f.rays.size → Fin f.rays.size := finRotate _
  let getG (u : Fin g.rays.size) := g.rays[u.val]'u.isLt
  let X (u : Fin f.rays.size) := rayDet (getG (e i)) (getG (e u))
  let Y (u : Fin f.rays.size) := rayDet f.rays[i] f.rays[u]
  have step (n : ℕ) : X (turn^[n] i) = Y (turn^[n] i) ∧
      X (turn (turn^[n] i)) = Y (turn (turn^[n] i)) := by
    induction n with
    | zero =>
      change X i = Y i ∧ X (turn i) = Y (turn i)
      constructor
      · simp only [X, Y, rayDet_self]
      · have matchNext := congrArg (fun k => rayDet (getG (e i)) (getG k)) (succ i)
        exact (matchNext.trans (g.smoothCycle.det_succ (e i))).trans (f.smoothCycle.det_succ i).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.2, ?_⟩
      let u := turn^[n] i
      have hF : Y (turn (turn u)) = f.wallCoefficient (turn u) * Y (turn u) - Y u := by
        simpa only [Y, turn, Equiv.symm_apply_apply] using wallDet_succ f f.rays[i] (turn u)
      have hG := wallDet_succ g g.rays[e i] (e (turn u))
      have next : finRotate _ (e (turn u)) = e (turn (turn u)) := (succ (turn u)).symm
      have previous : (finRotate _).symm (e (turn u)) = e u := by
        rw [succ u, Equiv.symm_apply_apply]
      change rayDet (getG (e i)) (getG (finRotate _ (e (turn u)))) =
        g.wallCoefficient (e (turn u)) * X (turn u) -
          rayDet (getG (e i)) (getG ((finRotate _).symm (e (turn u)))) at hG
      rw [next, previous, wall] at hG
      change X (turn (turn u)) = f.wallCoefficient (turn u) * X (turn u) - X u at hG
      exact hG.trans (by rw [ih.1, ih.2]; exact hF.symm)
  have := i.neZero
  let k := j - i
  have reach : turn^[k.val] i = j := by
    change (finRotate f.rays.size)^[k.val] i = j
    rw [← finCycle_eq_finRotate_iterate (k := k)]
    rw [finCycle_apply, add_comm, sub_add_cancel]
  exact reach ▸ (step k.val).1

@[simp] theorem ofWallCoefficients_rays {f g : Fan} (e : Fin f.rays.size ≃ Fin g.rays.size)
    (succ : ∀ i, e (finRotate _ i) = finRotate _ (e i))
    (wall : ∀ i, g.wallCoefficient (e i) = f.wallCoefficient i) :
    (ofWallCoefficients e succ wall).rays = e := by
  unfold ofWallCoefficients
  rfl

variable {f g : Fan} (e : FrameChange f g)

/-- Reindex the free toric generators and keep the label indices. -/
private def generatorIndex (r : ℕ) := e.rays.sumCongr (Equiv.refl (Fin r))

@[simp] private theorem generatorIndex_inl (r : ℕ) (i : Fin f.rays.size) :
    e.generatorIndex r (.inl i) = .inl (e.rays i) := by rfl

@[simp] private theorem generatorIndex_inr (r : ℕ) (i : Fin r) :
    e.generatorIndex r (.inr i) = .inr i := by rfl

@[simp] private theorem generatorIndex_symm (r : ℕ) :
    e.symm.generatorIndex r = (e.generatorIndex r).symm := by
  unfold generatorIndex
  rw [FrameChange.symm_rays]
  rfl

/-- Permute the free coefficients by the cyclic ray identification. -/
private def generators (r : ℕ) : f.Generators r ≃ₗ[ℤ] g.Generators r :=
  LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.generatorIndex r)

private theorem generators_apply (r : ℕ) (x : f.Generators r) (i : Fin g.rays.size ⊕ Fin r) :
    e.generators r x i = x ((e.generatorIndex r).symm i) := by
  rfl

private theorem charCoordinates (p : Fan) (r : ℕ) (m : ℤ × ℤ) (u v j : Fin p.rays.size)
    (h : rayDet p.rays[u] p.rays[v] = 1) :
    p.characterRelations r m (.inl j) =
      p.characterRelations r m (.inl u) * rayDet p.rays[j] p.rays[v] +
        p.characterRelations r m (.inl v) * rayDet p.rays[u] p.rays[j] := by
  have eq := congrArg (fun w : ℤ × ℤ => m.1 * w.1 + m.2 * w.2)
    (determinant_coordinates p.rays[u] p.rays[v] p.rays[j] h)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at eq
  simp only [characterRelations, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
  linear_combination -eq

private theorem generators_character (r : ℕ) (m : ℤ × ℤ) :
    ∃ n, e.generators r (f.characterRelations r m) = g.characterRelations r n := by
  let u := e.rays f.first
  let v := e.rays f.second
  let a := f.characterRelations r m (.inl f.first)
  let b := f.characterRelations r m (.inl f.second)
  refine ⟨(a * g.rays[v].2 - b * g.rays[u].2, b * g.rays[u].1 - a * g.rays[v].1), ?_⟩
  funext j
  rw [generators_apply]
  cases j with
  | inl j =>
    change f.characterRelations r m (.inl (e.rays.symm j)) = _
    rw [charCoordinates f r m f.first f.second _ f.det_first_second]
    have h₁ := e.det_eq (e.rays.symm j) f.second
    have h₂ := e.det_eq f.first (e.rays.symm j)
    simp only [Equiv.apply_symm_apply] at h₁ h₂
    rw [← h₁, ← h₂]
    change a * rayDet g.rays[j] g.rays[v] + b * rayDet g.rays[u] g.rays[j] =
      (a * g.rays[v].2 - b * g.rays[u].2) * g.rays[j].1 +
      (b * g.rays[u].1 - a * g.rays[v].1) * g.rays[j].2
    simp only [rayDet, Matrix.det_fin_two_of]
    ring
  | inr _ => rfl

private theorem characters_killed (r : ℕ) (m : ℤ × ℤ) :
    g.reduce r (e.generators r (f.characterRelations r m)) = 0 := by
  obtain ⟨n, hn⟩ := e.generators_character r m
  rw [hn, g.reduce_character]

/-- Transport integer coordinates by reindexing generators modulo the character relations. -/
def coordinates (r : ℕ) : f.Coordinates r ≃ₗ[ℤ] g.Coordinates r :=
  reindexCoordinatesEquiv (e.generatorIndex r) (e.characters_killed r) (by
    rw [← e.generatorIndex_symm]
    exact e.symm.characters_killed r)

@[simp] theorem coordinates_symm (r : ℕ) :
    (e.coordinates r).symm = e.symm.coordinates r := by
  apply LinearEquiv.ext
  intro x
  change reindexCoordinates (e.generatorIndex r).symm x =
    reindexCoordinates (e.symm.generatorIndex r) x
  rw [e.generatorIndex_symm]

@[simp] theorem coordinates_refl (f : Fan) (r : ℕ) :
    (FrameChange.refl f).coordinates r = LinearEquiv.refl ℤ (f.Coordinates r) := by
  apply LinearEquiv.ext
  intro x
  change f.reduce r ((FrameChange.refl f).generators r (f.expand r x)) = x
  have generators : (FrameChange.refl f).generators r (f.expand r x) = f.expand r x := by
    funext i
    rw [generators_apply]
    cases i with
    | inl i => simp only [← generatorIndex_symm, generatorIndex_inl, FrameChange.symm_rays,
        refl_rays, Equiv.refl_symm, Equiv.refl_apply]
    | inr i => simp only [← generatorIndex_symm, generatorIndex_inr]
  rw [generators, f.reduce_expand]

private theorem coordinates_reduce (r : ℕ) (x : f.Generators r) :
    e.coordinates r (f.reduce r x) = g.reduce r (e.generators r x) :=
  reindexCoordinates_reduce (e.generatorIndex r) (e.characters_killed r) x

theorem coordinates_trans {h : Fan} (d : FrameChange g h) (r : ℕ) :
    (e.trans d).coordinates r = (e.coordinates r).trans (d.coordinates r) := by
  have gens (x : f.Generators r) : (e.trans d).generators r x = d.generators r (e.generators r x) := by
    funext j
    simp only [generators_apply, ← generatorIndex_symm]
    cases j with
    | inl j => simp only [generatorIndex_inl, FrameChange.symm_rays, trans_rays_symm]
    | inr j => simp only [generatorIndex_inr]
  apply LinearEquiv.ext
  intro x
  have hx : f.reduce r (f.expand r x) = x := f.reduce_expand r x
  rw [← hx, LinearEquiv.trans_apply, coordinates_reduce, coordinates_reduce, coordinates_reduce, gens]

/-- Total toric classes follow the ray identification. -/
theorem coordinates_toricBoundary (r : ℕ) (i : Fin f.rays.size) :
    e.coordinates r (f.toricBoundary r i) = g.toricBoundary r (e.rays i) := by
  rw [f.toricBoundary_eq_reduce, e.coordinates_reduce]
  change g.reduce r ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.generatorIndex r))
    (Pi.single (.inl i) 1)) = _
  rw [LinearEquiv.piCongrLeft'_single, g.toricBoundary_eq_reduce]
  rfl

/-- Exceptional label classes retain their numbering. -/
theorem coordinates_label (r : ℕ) (i : Fin r) :
    e.coordinates r (Pi.single (.inr i) 1) = Pi.single (.inr i) 1 := by
  rw [← f.reduce_exceptional_unit, e.coordinates_reduce]
  change g.reduce r ((LinearEquiv.piCongrLeft' ℤ (fun _ => ℤ) (e.generatorIndex r))
    (Pi.single (.inr i) 1)) = _
  rw [LinearEquiv.piCongrLeft'_single]
  exact g.reduce_exceptional_unit r i

theorem coordinates_label_apply (r : ℕ) (x : f.Coordinates r) (i : Fin r) :
    e.coordinates r x (.inr i) = x (.inr i) := by
  change (g.reduce r (e.generators r (f.expand r x))) (.inr i) = _
  rw [reduce_label_apply, generators_apply]
  rfl

private theorem fullGram_entry (r : ℕ) (i j : Fin f.rays.size ⊕ Fin r) :
    g.fullGram r (e.generatorIndex r i) (e.generatorIndex r j) = f.fullGram r i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hwall : g.wallCoefficient (e.rays i) = f.wallCoefficient i := by
        simpa only [wallCoefficient, e.pred_eq, e.succ_eq] using
          e.det_eq ((finRotate f.rays.size).symm i) (finRotate f.rays.size i)
      simp only [generatorIndex_inl, fullGram]
      rw [← e.pred_eq, ← e.succ_eq, hwall]
      simp only [e.rays.injective.eq_iff]
    | inr j => rfl
  | inr i => cases j <;> rfl

/-- The computed coordinate equivalence preserves the reduced Gram pairing. -/
theorem coordinates_pairing (r : ℕ) (x y : f.Coordinates r) :
    (g.gram r).toBilin' (e.coordinates r x) (e.coordinates r y) = (f.gram r).toBilin' x y := by
  exact reindexCoordinates_pairing (e.generatorIndex r) (e.fullGram_entry r) x y

/-- Reducing after a change of ray and label coefficients agrees with the frame action. -/
theorem coordinates_reduce_coefficients (r : ℕ) (a : Fin g.rays.size → ℤ) (b : Fin r → ℤ) :
    e.coordinates r (f.reduce r (Sum.elim (a ∘ e.rays) b)) = g.reduce r (Sum.elim a b) := by
  rw [coordinates_reduce]
  congr 1
  funext i
  rw [generators_apply, ← generatorIndex_symm]
  cases i <;> simp only [generatorIndex_inl, generatorIndex_inr, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def, FrameChange.symm_rays, Equiv.apply_symm_apply]

/-- The all-ones toric coefficients and unchanged label coefficients transport literally. -/
theorem coordinates_reduce_const (r : ℕ) (a : ℤ) (labels : Fin r → ℤ) :
    e.coordinates r (f.reduce r (Sum.elim (fun _ => a) labels)) =
      g.reduce r (Sum.elim (fun _ => a) labels) :=
  e.coordinates_reduce_coefficients r (fun _ => a) labels

/-- Equality casts on the two fans commute with the computed coordinate map. -/
theorem coordinates_cast {f g f' g' : Fan} (e : FrameChange f g) (hf : f' = f) (hg : g = g')
    (r : ℕ) (x : f'.Coordinates r) :
    (hf.symm ▸ (hg ▸ e : FrameChange f g') : FrameChange f' g').coordinates r x =
      (hg ▸ e.coordinates r (hf ▸ x) : g'.Coordinates r) := by
  cases hf
  cases hg
  rfl

end ClusterFactorization.Fan.FrameChange
