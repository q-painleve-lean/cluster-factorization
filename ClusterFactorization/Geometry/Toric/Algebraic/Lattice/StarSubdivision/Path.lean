/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement
public import ClusterFactorization.LinearAlgebra.FreeModule.Int.Coordinates
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Intersection

/-! # Orthogonal coordinates along a sequence of fan stars -/

public section

namespace ClusterFactorization.Fan.StarPath

/-- Coordinates of the base fan followed by the total-transform corner coefficients.
The inverse recovers the base coordinates and every corner coefficient. -/
def coordinates {f g : Fan} (path : StarPath f g) (r : ℕ) :
    (f.Coordinates r × (Fin path.edges.length → ℤ)) ≃ₗ[ℤ] g.Coordinates r :=
  match path with
  | .nil f => (LinearEquiv.prodUnique : (f.Coordinates r × (Fin 0 → ℤ)) ≃ₗ[ℤ] f.Coordinates r)
  | @cons f _ edge rest =>
    let tail := Fin rest.edges.length → ℤ
    let old := f.Coordinates r
    (LinearEquiv.refl ℤ old).prodCongr (Lattice.firstCoord rest.edges.length) ≪≫ₗ
      (LinearEquiv.prodAssoc ℤ old ℤ tail).symm ≪≫ₗ
      (f.starCoordinatesEquiv edge r).prodCongr (LinearEquiv.refl ℤ tail) ≪≫ₗ
      rest.coordinates r

@[simp] theorem coordinates_nil (f : Fan) (r : ℕ) (x : f.Coordinates r)
    (c : Fin 0 → ℤ) : (StarPath.nil f).coordinates r (x, c) = x := by
  rfl

theorem coordinates_cons {f g : Fan} (j : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide j) g) (r : ℕ) (x : f.Coordinates r)
    (c : Fin (tail.edges.length + 1) → ℤ) :
    (StarPath.cons j tail).coordinates r (x, c) =
      tail.coordinates r (f.starCoordinatesEquiv j r (x, c 0), fun i => c i.succ) := by
  change tail.coordinates r (f.starCoordinatesEquiv j r (x, (Lattice.firstCoord _ c).1),
    (Lattice.firstCoord _ c).2) = _
  have ht : (Lattice.firstCoord tail.edges.length c).2 = fun i => c i.succ :=
    funext (fun i => Lattice.firstCoord_snd c i)
  rw [Lattice.firstCoord_fst, ht]

/-- In the computed path basis the old form is an orthogonal summand and all
total-transform corner directions have the negative identity pairing. -/
theorem coordinates_pairing {f g : Fan} (path : StarPath f g) (r : ℕ) :
    ∀ x y : f.Coordinates r × (Fin path.edges.length → ℤ),
      (g.gram r).toBilin' (path.coordinates r x) (path.coordinates r y) =
        (f.gram r).toBilin' x.1 y.1 - ∑ i, x.2 i * y.2 i := by
  induction path with
  | nil f =>
    intro x y
    change (f.gram r).toBilin' x.1 y.1 = (f.gram r).toBilin' x.1 y.1 - ∑ i : Fin 0, x.2 i * y.2 i
    simp
  | @cons f g edge rest ih =>
    intro x y
    rw [coordinates_cons, coordinates_cons, ih, f.starCoordinatesEquiv_pairing]
    change (f.gram r).toBilin' x.1 y.1 - x.2 0 * y.2 0 -
      (∑ i : Fin rest.edges.length, x.2 i.succ * y.2 i.succ) =
        (f.gram r).toBilin' x.1 y.1 - ∑ i : Fin (rest.edges.length + 1), x.2 i * y.2 i
    rw [Fin.sum_univ_succ, sub_sub]

/-- Transport all the toric coefficients along the successive corners of a star path. -/
def toricCoefficients {f g : Fan} (path : Fan.StarPath f g)
    (a : Fin f.rays.size → ℤ) (m : Fin path.edges.length → ℤ) : Fin g.rays.size → ℤ :=
  match path with
  | .nil _ => a
  | @Fan.StarPath.cons f _ j tail =>
    toricCoefficients tail (starCoefficients f j a (m (0 : Fin (tail.edges.length + 1)))) (fun i => m i.succ)

@[simp] theorem toricCoefficients_nil (f : Fan) (a : Fin f.rays.size → ℤ)
    (m : Fin (StarPath.nil f).edges.length → ℤ) :
    (StarPath.nil f).toricCoefficients a m = a := by
  rfl

theorem toricCoefficients_cons {f g : Fan} (j : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide j) g) (a : Fin f.rays.size → ℤ)
    (m : Fin (tail.edges.length + 1) → ℤ) :
    (StarPath.cons j tail).toricCoefficients a m =
      tail.toricCoefficients (f.starCoefficients j a (m 0)) (fun i => m i.succ) := by
  rfl

/-- The transported toric coefficients and the untouched label coefficients give
exactly the class in the simultaneous corner coordinates of the path. -/
theorem reduce_toricCoefficients {f g : Fan} (path : Fan.StarPath f g) (r : ℕ) :
    ∀ a (m : Fin path.edges.length → ℤ) (e : Fin r → ℤ),
      g.reduce r (Sum.elim (toricCoefficients path a m) e) =
        path.coordinates r (f.reduce r (Sum.elim a e), fun i => -m i) := by
  induction path with
  | nil f =>
    intro a m e
    exact (Fan.StarPath.coordinates_nil f r (f.reduce r (Sum.elim a e)) (fun i => -m i)).symm
  | @cons f g j tail ih =>
    intro a m e
    let v := m (0 : Fin (tail.edges.length + 1))
    let tailM : Fin tail.edges.length → ℤ := fun i => m i.succ
    change g.reduce r (Sum.elim (toricCoefficients tail (starCoefficients f j a v) tailM) e) = _
    calc
      _ = tail.coordinates r ((f.starSubdivide j).reduce r (Sum.elim (starCoefficients f j a v) e),
          fun i => -tailM i) := ih (starCoefficients f j a v) tailM e
      _ = tail.coordinates r (f.starCoordinatesEquiv j r (f.reduce r (Sum.elim a e), -v),
          fun i => -tailM i) := by
        exact congrArg (fun z => tail.coordinates r (z, fun i => -tailM i))
          (f.starCoordinatesEquiv_coefficients j r a v e).symm
      _ = _ := (Fan.StarPath.coordinates_cons j tail r (f.reduce r (Sum.elim a e))
        (fun i : Fin (tail.edges.length + 1) => -m i)).symm

theorem toricCoefficients_canonical {f g : Fan} (path : Fan.StarPath f g) :
    toricCoefficients path (fun _ => -1) (fun _ => -1) = fun _ => -1 := by
  induction path with
  | nil => rfl
  | @cons f g j tail ih =>
    have h : starCoefficients f j (fun _ => -1) (-1) = fun _ => -1 := by
      funext k
      rcases f.starSubdivide_eq_inserted_or_lift j k with rfl | ⟨l, rfl⟩ <;> simp
    change toricCoefficients tail (starCoefficients f j (fun _ => -1) (-1))
      (fun _ => -1) = _
    rw [h, ih]

end ClusterFactorization.Fan.StarPath
