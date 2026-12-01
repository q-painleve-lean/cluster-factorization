/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Path
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.Boundary.Pairing
public import Mathlib.Algebra.Group.Submonoid.Operations

import Mathlib.Tactic.Ring

/-! # Incidence along a marked fan refinement -/

public section

namespace ClusterFactorization.Fan.StarPath

/-- Follow a ray of the base fan through the path. -/
def rayPosition {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size) : Fin g.rays.size :=
  match path with
  | .nil _ => u
  | .cons edge tail => tail.rayPosition (f.starSubdivideLift edge u)

@[simp] theorem rayPosition_nil (f : Fan) (u : Fin f.rays.size) :
    (StarPath.nil f).rayPosition u = u := by rw [rayPosition]

theorem rayPosition_cons {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (u : Fin f.rays.size) :
    (StarPath.cons edge tail).rayPosition u = tail.rayPosition (f.starSubdivideLift edge u) := by
  rw [rayPosition]

/-- Record which succeeding star centers lie on the strict transform of a base ray. -/
def rayIncidence {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size) :
    Fin path.edges.length → ℤ :=
  match path with
  | .nil _ => Fin.elim0
  | .cons edge tail => Fin.cons (f.starEndpointCoefficient edge u)
      (tail.rayIncidence (f.starSubdivideLift edge u))

@[simp] theorem rayIncidence_cons_zero {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (u : Fin f.rays.size) :
    (StarPath.cons edge tail).rayIncidence u 0 = f.starEndpointCoefficient edge u := by
  rfl

@[simp] theorem rayIncidence_cons_succ {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (u : Fin f.rays.size) (c : Fin tail.edges.length) :
    (StarPath.cons edge tail).rayIncidence u c.succ = tail.rayIncidence (f.starSubdivideLift edge u) c := by
  rfl

private theorem endpointCoefficient_zero_or_one (f : Fan) (edge u : Fin f.rays.size) :
    f.starEndpointCoefficient edge u = 0 ∨ f.starEndpointCoefficient edge u = 1 := by
  by_cases h : u = edge
  · subst u
    exact Or.inr (by simp only [Fan.starEndpointCoefficient, ite_true, ite_false,
      Ne.symm (f.finRotate_ne_self edge), add_zero])
  · by_cases h' : u = finRotate f.rays.size edge
    · exact Or.inr (by rw [Fan.starEndpointCoefficient, ite_eq_right h, ite_eq_left h', zero_add])
    · exact Or.inl (by simp only [Fan.starEndpointCoefficient, h, h', ite_false, add_zero])

theorem rayIncidence_zero_or_one {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size)
    (i : Fin path.edges.length) : path.rayIncidence u i = 0 ∨ path.rayIncidence u i = 1 := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [rayIncidence, Fin.cons_zero] using endpointCoefficient_zero_or_one f edge u
    · simpa only [rayIncidence, Fin.cons_succ] using ih (f.starSubdivideLift edge u) j

theorem rayPosition_ray {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size) :
    g.rays[path.rayPosition u] = f.rays[u] := by
  induction path with
  | nil => rfl
  | @cons f g edge tail ih =>
    exact (ih (f.starSubdivideLift edge u)).trans (f.starSubdivide_get_lift edge u)

/-- Base ray positions remain injective through a refinement. -/
theorem rayPosition_injective {f g : Fan} (path : StarPath f g) :
    Function.Injective path.rayPosition := by
  intro i j eq
  exact f.ray_index_injective ((path.rayPosition_ray i).symm.trans
    ((congrArg (fun k : Fin g.rays.size => g.rays[k]) eq).trans (path.rayPosition_ray j)))

/-- In the path splitting, the strict toric generator has one negative incidence
coordinate for each corner center on it. -/
theorem coordinates_toric_ray {f g : Fan} (path : StarPath f g) (r : ℕ)
    (u : Fin f.rays.size) :
    path.coordinates r (f.toricBoundary r u, fun i => -path.rayIncidence u i) =
      g.toricBoundary r (path.rayPosition u) := by
  induction path with
  | nil f => exact coordinates_nil f r (f.toricBoundary r u) _
  | @cons f g edge tail ih =>
    simp only [rayIncidence, rayPosition]
    rw [coordinates_cons edge tail]
    simp only [Fin.cons_zero, Fin.cons_succ,
      f.starCoordinatesEquiv_strictToricBoundary]
    exact ih (f.starSubdivideLift edge u)

/-- Star paths with the same starting ray count and edge positions have the
same strict ray positions and incidence coefficients. -/
theorem rayData_eq_of_edges {f g f' g' : Fan} (a : StarPath f g) (b : StarPath f' g')
    (size : f.rays.size = f'.rays.size) (edges : a.edges = b.edges) (u : Fin f.rays.size) :
    (a.rayPosition u).val = (b.rayPosition (finCongr size u)).val ∧
      ∀ i : Fin a.edges.length, a.rayIncidence u i =
        b.rayIncidence (finCongr size u) (finCongr (congrArg List.length edges) i) := by
  induction a generalizing f' g' with
  | nil f =>
    cases b with
    | nil f' =>
      rw [rayPosition_nil, rayPosition_nil]
      exact ⟨rfl, fun i => i.elim0⟩
    | cons _ _ => contradiction
  | @cons f g edge tail ih =>
    cases b with
    | nil _ => contradiction
    | @cons f' g' other rest =>
      have eqs := List.cons.inj edges
      let a' := f.starSubdivide edge
      let b' := f'.starSubdivide other
      have sz : a'.rays.size = b'.rays.size := by
        rw [f.starSubdivide_size edge, f'.starSubdivide_size other, size]
      let lift := f.starSubdivideLift edge u
      have lift_eq : finCongr sz lift = f'.starSubdivideLift other (finCongr size u) := by
        apply Fin.val_injective
        simp only [lift, finCongr_apply, Fin.val_cast, Fan.starSubdivideLift_val, eqs.1]
      obtain ⟨position, incidence⟩ := ih rest sz eqs.2 lift
      rw [lift_eq] at position incidence
      constructor
      · rw [rayPosition_cons, rayPosition_cons]
        exact position
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · have castZero : finCongr (congrArg List.length edges) (0 : Fin (tail.edges.length + 1)) = 0 :=
            Fin.ext rfl
          rw [castZero, rayIncidence_cons_zero, rayIncidence_cons_zero]
          have hEdge : finCongr size edge = other := Fin.ext eqs.1
          have eqLeft : u = edge ↔ finCongr size u = other := by
            rw [← hEdge, Equiv.apply_eq_iff_eq]
          have eqRight : u = finRotate _ edge ↔ finCongr size u = finRotate _ other := by
            rw [← hEdge, ← Fin.finCongr_rotate size, Equiv.apply_eq_iff_eq]
          simp only [Fan.starEndpointCoefficient, ← eqLeft, ← eqRight]
        · have castSucc : finCongr (congrArg List.length edges) j.succ =
              (finCongr (congrArg List.length eqs.2) j).succ := Fin.ext rfl
          rw [castSucc, rayIncidence_cons_succ, rayIncidence_cons_succ]
          exact incidence j

/-- Follow the ray created by a corner to its position in the final fan. -/
def cornerPosition {f g : Fan} (path : StarPath f g) :
    Fin path.edges.length → Fin g.rays.size :=
  match path with
  | .nil _ => Fin.elim0
  | .cons edge tail => Fin.cons (tail.rayPosition (f.starSubdivideInserted edge)) tail.cornerPosition

@[simp] theorem cornerPosition_cons_zero {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) :
    (StarPath.cons edge tail).cornerPosition 0 = tail.rayPosition (f.starSubdivideInserted edge) := by
  rfl

@[simp] theorem cornerPosition_cons_succ {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (c : Fin tail.edges.length) :
    (StarPath.cons edge tail).cornerPosition c.succ = tail.cornerPosition c := by
  rfl

/-- A final ray that came from the base never came from a later insertion. -/
theorem cornerPosition_ne_rayPosition {f g : Fan} (path : StarPath f g)
    (i : Fin path.edges.length) (u : Fin f.rays.size) :
    path.cornerPosition i ≠ path.rayPosition u := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [cornerPosition_cons_zero, rayPosition_cons]
      exact tail.rayPosition_injective.ne (f.starSubdivideLift_ne_inserted edge u).symm
    · rw [cornerPosition_cons_succ, rayPosition_cons]
      exact ih i (f.starSubdivideLift edge u)

/-- Each final ray comes from the base fan or was inserted by a corner. -/
theorem rayPosition_or_cornerPosition {f g : Fan} (path : StarPath f g) (u : Fin g.rays.size) :
    (∃ j : Fin f.rays.size, path.rayPosition j = u) ∨
      ∃ i : Fin path.edges.length, path.cornerPosition i = u := by
  induction path with
  | nil => exact Or.inl ⟨u, rfl⟩
  | @cons f g edge tail ih =>
    rcases ih u with ⟨j, hj⟩ | ⟨i, hi⟩
    · rcases f.starSubdivide_eq_inserted_or_lift edge j with rfl | ⟨k, rfl⟩
      · exact Or.inr ⟨0, hj⟩
      · exact Or.inl ⟨k, hj⟩
    · exact Or.inr ⟨i.succ, by simpa only [cornerPosition, Fin.cons_succ] using hi⟩

/-- At a corner, count incidence with the strict transform of an earlier corner ray. -/
def cornerIncidence {f g : Fan} (path : StarPath f g) :
    Fin path.edges.length → Fin path.edges.length → ℤ :=
  match path with
  | .nil _ => Fin.elim0
  | .cons edge tail => Fin.cons
      (Fin.cons 0 (tail.rayIncidence (f.starSubdivideInserted edge)))
      (fun i => Fin.cons 0 (tail.cornerIncidence i))

@[simp] theorem cornerIncidence_cons_zero_succ {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (c : Fin tail.edges.length) :
    (StarPath.cons edge tail).cornerIncidence 0 c.succ =
      tail.rayIncidence (f.starSubdivideInserted edge) c := by
  rfl

@[simp] theorem cornerIncidence_cons_succ_succ {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (i c : Fin tail.edges.length) :
    (StarPath.cons edge tail).cornerIncidence i.succ c.succ = tail.cornerIncidence i c := by
  rfl

theorem cornerIncidence_eq_zero {f g : Fan} (path : StarPath f g)
    (i j : Fin path.edges.length) (h : j ≤ i) : path.cornerIncidence i j = 0 := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    change Fin (tail.edges.length + 1) at i j
    revert h
    refine Fin.cases (fun j => ?_) (fun k j => ?_) i j
    · intro h
      have hj : j = 0 := Fin.le_zero_iff.mp h
      simp [hj, cornerIncidence]
    · refine Fin.cases (fun _ => by simp [cornerIncidence]) (fun j h => ?_) j
      simp only [cornerIncidence, Fin.cons_succ]
      exact ih k j (Fin.succ_le_succ_iff.mp h)

/-- A fixed list of subdivision positions also determines the corner-to-corner incidence. -/
theorem cornerIncidence_eq_of_edges {f g f' g' : Fan} (a : StarPath f g) (b : StarPath f' g')
    (size : f.rays.size = f'.rays.size) (edges : a.edges = b.edges) (i j : Fin a.edges.length) :
    let e := finCongr (congrArg List.length edges)
    a.cornerIncidence i j = b.cornerIncidence (e i) (e j) := by
  induction a generalizing f' g' with
  | nil f => exact i.elim0
  | @cons f g edge tail ih =>
    cases b with
    | nil _ => contradiction
    | @cons f' g' other rest =>
      let a' := StarPath.cons edge tail
      let b' := StarPath.cons other rest
      let e := finCongr (congrArg List.length edges)
      change a'.cornerIncidence i j = b'.cornerIncidence (e i) (e j)
      have hs := List.cons.inj edges
      have sz : (f.starSubdivide edge).rays.size = (f'.starSubdivide other).rays.size := by
        rw [f.starSubdivide_size, f'.starSubdivide_size, size]
      let tailIndex := finCongr (congrArg List.length hs.2)
      have zero : e (0 : Fin (tail.edges.length + 1)) = 0 := Fin.ext rfl
      have advance (i : Fin tail.edges.length) : e i.succ = (tailIndex i).succ := Fin.ext rfl
      revert i
      refine Fin.cases ?_ (fun j => ?_) j
      · intro i
        rw [zero, a'.cornerIncidence_eq_zero i 0 (Fin.zero_le _),
          b'.cornerIncidence_eq_zero (e i) 0 (Fin.zero_le _)]
      · intro i
        rw [advance]
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [zero, cornerIncidence_cons_zero_succ, cornerIncidence_cons_zero_succ]
          have ray : finCongr sz (f.starSubdivideInserted edge) = f'.starSubdivideInserted other := by
            apply Fin.val_injective
            simp only [finCongr_apply, Fin.val_cast, Fan.starSubdivideInserted_val, hs.1]
          have eq := (tail.rayData_eq_of_edges rest sz hs.2 (f.starSubdivideInserted edge)).2 j
          rwa [ray] at eq
        · rw [advance, cornerIncidence_cons_succ_succ, cornerIncidence_cons_succ_succ]
          exact ih rest sz hs.2 i j

/-- Rays separated by other rays on both sides never meet a later corner. -/
private theorem not_both_incident {f g : Fan} (path : StarPath f g) (u v : Fin f.rays.size)
    (different : u ≠ v) (uv : finRotate _ u ≠ v) (vu : finRotate _ v ≠ u)
    (i : Fin path.edges.length) : path.rayIncidence u i ≠ 0 → path.rayIncidence v i = 0 := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases (fun hu => ?_) (fun j hu => ?_) i
    · rw [rayIncidence_cons_zero] at hu ⊢
      by_contra hv
      rcases (f.starEndpointCoefficient_ne_zero_iff edge u).mp hu with hu | hu <;>
        rcases (f.starEndpointCoefficient_ne_zero_iff edge v).mp hv with hv | hv
      · exact different (hu.trans hv.symm)
      · exact uv ((congrArg (finRotate _) hu).trans hv.symm)
      · exact vu ((congrArg (finRotate _) hv).trans hu.symm)
      · exact different (hu.trans hv.symm)
    · have lift := f.starSubdivideLift_injective edge
      have hnext (a b : Fin f.rays.size) (hab : finRotate _ a ≠ b) :
          finRotate _ (f.starSubdivideLift edge a) ≠ f.starSubdivideLift edge b := by
        by_cases ha : a = edge
        · subst a
          rw [f.starSubdivide_succ_edge]
          exact (f.starSubdivideLift_ne_inserted edge b).symm
        · rw [f.starSubdivide_succ_lift edge a ha]
          exact lift.ne hab
      rw [rayIncidence_cons_succ] at hu ⊢
      exact ih (f.starSubdivideLift edge u) (f.starSubdivideLift edge v)
        (lift.ne different) (hnext u v uv) (hnext v u vu) j hu

/-- A corner sharing a base ray and an earlier exceptional ray descends from
an earlier corner on the same base ray. -/
theorem rayIncidence_ne_zero_of_corner {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size)
    (i j : Fin path.edges.length) (onRay : path.rayIncidence u j ≠ 0)
    (onCorner : path.cornerIncidence i j ≠ 0) : path.rayIncidence u i ≠ 0 := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    revert onRay onCorner
    refine Fin.cases (motive := fun j => (StarPath.cons edge tail).rayIncidence u j ≠ 0 →
      (StarPath.cons edge tail).cornerIncidence i j ≠ 0 →
      (StarPath.cons edge tail).rayIncidence u i ≠ 0) ?_ (fun q => ?_) j
    · intro _ h
      exact (h (cornerIncidence_eq_zero _ _ _ (Fin.zero_le _))).elim
    · refine Fin.cases (motive := fun i => (StarPath.cons edge tail).rayIncidence u q.succ ≠ 0 →
        (StarPath.cons edge tail).cornerIncidence i q.succ ≠ 0 →
        (StarPath.cons edge tail).rayIncidence u i ≠ 0) ?_ (fun p => ?_) i
      · intro hu hi
        rw [rayIncidence_cons_succ] at hu
        rw [cornerIncidence_cons_zero_succ] at hi
        rw [rayIncidence_cons_zero]
        intro hz
        have noEnds := mt (f.starEndpointCoefficient_ne_zero_iff edge u).mpr (not_not_intro hz)
        have hleft : u ≠ edge := fun h => noEnds (Or.inl h)
        have hright : u ≠ finRotate _ edge := fun h => noEnds (Or.inr h)
        let a := f.starSubdivideLift edge u
        let b := f.starSubdivideInserted edge
        have hab : finRotate _ a ≠ b := by
          rw [f.starSubdivide_succ_lift edge u hleft]
          exact f.starSubdivideLift_ne_inserted edge _
        have hba : finRotate _ b ≠ a := by
          rw [f.starSubdivide_succ_inserted]
          exact (f.starSubdivideLift_injective edge).ne hright.symm
        exact hi (tail.not_both_incident a b (f.starSubdivideLift_ne_inserted edge u) hab hba q hu)
      · intro hu hi
        rw [rayIncidence_cons_succ] at hu ⊢
        rw [cornerIncidence_cons_succ_succ] at hi
        exact ih (f.starSubdivideLift edge u) p q hu hi

/-- A corner without earlier exceptional incidences stays so when prepending a subdivision off
the base ray containing that corner. -/
theorem cornerIncidence_cons_eq_zero_of_rayIncidence {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (u : Fin f.rays.size) (j : Fin tail.edges.length)
    (onRay : (StarPath.cons edge tail).rayIncidence u j.succ ≠ 0)
    (off : (StarPath.cons edge tail).rayIncidence u 0 = 0)
    (proper : ∀ i, tail.cornerIncidence i j = 0) :
    ∀ a, (StarPath.cons edge tail).cornerIncidence a j.succ = 0 := by
  intro a
  refine Fin.cases ?_ (fun i => ?_) a
  · by_contra inc
    exact ((StarPath.cons edge tail).rayIncidence_ne_zero_of_corner u 0 j.succ onRay inc) off
  · simpa only [cornerIncidence_cons_succ_succ] using proper i

theorem cornerIncidence_zero_or_one {f g : Fan} (path : StarPath f g)
    (i j : Fin path.edges.length) : path.cornerIncidence i j = 0 ∨ path.cornerIncidence i j = 1 := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases (Or.inl rfl) (fun l => ?_) j
      simpa only [cornerIncidence, Fin.cons_zero, Fin.cons_succ] using
        tail.rayIncidence_zero_or_one (f.starSubdivideInserted edge) l
    · refine Fin.cases (Or.inl rfl) (fun l => ?_) j
      simpa only [cornerIncidence, Fin.cons_succ] using ih k l

/-- The strict toric generator created by a corner has its own exceptional coordinate
and negative coefficients for the later corners incident to it. -/
theorem coordinates_toric_corner {f g : Fan} (path : StarPath f g) (r : ℕ)
    (i : Fin path.edges.length) :
    path.coordinates r (0, fun j => (if j = i then (1 : ℤ) else 0) - path.cornerIncidence i j) =
      g.toricBoundary r (path.cornerPosition i) := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    change Fin (tail.edges.length + 1) at i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [cornerIncidence, cornerPosition, Fin.cons_zero]
      rw [coordinates_cons edge tail]
      simp only [Fin.cons_zero, Fin.cons_succ, ite_true, sub_zero, Fin.succ_ne_zero, ite_false,
        zero_sub, f.starCoordinatesEquiv_exceptional]
      exact tail.coordinates_toric_ray r (f.starSubdivideInserted edge)
    · simp only [cornerIncidence, cornerPosition, Fin.cons_succ]
      rw [coordinates_cons edge tail]
      have hn : (0 : Fin (tail.edges.length + 1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero k)
      have hz : f.starCoordinatesEquiv edge r (0, 0) = 0 :=
        (f.starCoordinatesEquiv edge r).map_zero
      simp only [Fin.cons_zero, Fin.cons_succ, hn, ite_false, sub_self, hz, Fin.succ_inj]
      exact ih k

/-- Pull back classes along the full refinement. -/
@[expose] def pullback {f g : Fan} (path : StarPath f g) (r : ℕ) : f.Coordinates r →ₗ[ℤ] g.Coordinates r :=
  (path.coordinates r).toLinearMap.comp (LinearMap.inl ℤ _ _)

theorem pullback_apply {f g : Fan} (path : StarPath f g) (r : ℕ) (x : f.Coordinates r) :
    path.pullback r x = path.coordinates r (x, 0) := rfl

@[simp] theorem pullback_nil (f : Fan) (r : ℕ) (x : f.Coordinates r) :
    (StarPath.nil f).pullback r x = x := by
  rw [pullback_apply]
  exact coordinates_nil f r x _

theorem pullback_cons {f g : Fan} (edge : Fin f.rays.size) (tail : StarPath (f.starSubdivide edge) g)
    (r : ℕ) (x : f.Coordinates r) :
    (StarPath.cons edge tail).pullback r x = tail.pullback r (f.starPullback edge r x) := by
  rw [pullback_apply, coordinates_cons, pullback_apply, f.starPullback_apply]
  rfl

/-- Pull back successively along concatenated star paths. -/
theorem pullback_append {f g h : Fan} (path : StarPath f g) (tail : StarPath g h)
    (r : ℕ) (x : f.Coordinates r) :
    (path.append tail).pullback r x = tail.pullback r (path.pullback r x) := by
  induction path with
  | nil => simp [StarPath.append]
  | cons edge rest ih =>
    rw [StarPath.append, pullback_cons, pullback_cons, ih]

/-- Moving the endpoint by equality transports the pullback by the same equality. -/
theorem pullback_toEndpoint {f g g' : Fan} (path : StarPath f g) (h : g = g')
    (r : ℕ) (x : f.Coordinates r) :
    (path.toEndpoint h).val.pullback r x = h ▸ path.pullback r x := by
  cases h
  rfl

/-- The full pullback preserves every interior exceptional generator. -/
theorem pullback_label {f g : Fan} (path : StarPath f g) (r : ℕ) (i : Fin r) :
    path.pullback r (Pi.single (.inr i) 1) = Pi.single (.inr i) 1 := by
  induction path with
  | nil => rw [pullback_apply, coordinates_nil]
  | @cons f g edge tail ih =>
    rw [pullback_cons, ← f.reduce_exceptional_unit r i, f.starPullback_label,
      (f.starSubdivide edge).reduce_exceptional_unit]
    exact ih

/-- The total-transform exceptional class of the indicated corner. -/
@[expose] def cornerExceptional {f g : Fan} (path : StarPath f g) (r : ℕ) (i : Fin path.edges.length) :
    g.Coordinates r :=
  path.coordinates r (0, fun j => if j = i then 1 else 0)

/-- Changing the endpoint by equality preserves the corner intersection entries. -/
theorem cornerIncidence_toEndpoint {f g g' : Fan} (path : StarPath f g) (h : g = g')
    (i j : Fin path.edges.length) :
    let index := finCongr (congrArg List.length (path.toEndpoint h).property.symm)
    (path.toEndpoint h).val.cornerIncidence (index i) (index j) = path.cornerIncidence i j := by
  cases h
  rfl

/-- Changing the endpoint by equality preserves the ray-to-corner intersection entries. -/
theorem rayIncidence_toEndpoint {f g g' : Fan} (path : StarPath f g) (h : g = g')
    (i : Fin f.rays.size) (j : Fin path.edges.length) :
    let index := finCongr (congrArg List.length (path.toEndpoint h).property.symm)
    (path.toEndpoint h).val.rayIncidence i (index j) = path.rayIncidence i j := by
  cases h
  rfl

/-- Changing the endpoint by equality transports the total-transform corner class. -/
theorem cornerExceptional_toEndpoint {f g g' : Fan} (path : StarPath f g) (h : g = g')
    (r : ℕ) (j : Fin path.edges.length) :
    (path.toEndpoint h).val.cornerExceptional r
      (finCongr (congrArg List.length (path.toEndpoint h).property.symm) j) =
      (h ▸ path.cornerExceptional r j : g'.Coordinates r) := by
  cases h
  rfl

/-- Pairing with a total-transform corner reads its negative coordinate. -/
theorem pairing_cornerExceptional {f g : Fan} (path : StarPath f g) (r : ℕ)
    (x : g.Coordinates r) (i : Fin path.edges.length) :
    (g.gram r).toBilin' x (path.cornerExceptional r i) =
      -((path.coordinates r).symm x).2 i := by
  let y := (path.coordinates r).symm x
  change _ = -y.2 i
  rw [← (path.coordinates r).apply_symm_apply x, cornerExceptional, coordinates_pairing]
  simp only [map_zero, zero_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The label multiplicities are read from the same base coordinates on any refinement. -/
theorem pairing_label {f g : Fan} (path : StarPath f g) (r : ℕ)
    (x : g.Coordinates r) (i : Fin r) :
    (g.gram r).toBilin' x (Pi.single (.inr i) 1) =
      -((path.coordinates r).symm x).1 (.inr i) := by
  let y := (path.coordinates r).symm x
  change _ = -y.1 (.inr i)
  rw [← path.pullback_label r i, pullback_apply, ← (path.coordinates r).apply_symm_apply x,
    coordinates_pairing]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
  exact f.gram_pairing_label r y.1 i

/-- The first corner class is the total transform of its inserted ray. -/
theorem cornerExceptional_cons_zero {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (r : ℕ) :
    (StarPath.cons edge tail).cornerExceptional r 0 =
      tail.pullback r ((f.starSubdivide edge).toricBoundary r (f.starSubdivideInserted edge)) := by
  rw [cornerExceptional, coordinates_cons, pullback_apply]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, f.starCoordinatesEquiv_exceptional]
  rfl

/-- Later corner classes are computed in the tail of the refinement. -/
theorem cornerExceptional_cons_succ {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) (r : ℕ) (i : Fin tail.edges.length) :
    (StarPath.cons edge tail).cornerExceptional r i.succ = tail.cornerExceptional r i := by
  rw [cornerExceptional, coordinates_cons, cornerExceptional]
  have hn : (0 : Fin (tail.edges.length + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  have hz : f.starCoordinatesEquiv edge r (0, 0) = 0 :=
    (f.starCoordinatesEquiv edge r).map_zero
  simp only [hn, ite_false, hz, Fin.succ_inj]

/-- Pairing a strict toric ray with a total-transform corner reads their incidence. -/
theorem pairing_corner_toric_ray {f g : Fan} (path : StarPath f g) (r : ℕ)
    (u : Fin f.rays.size) (i : Fin path.edges.length) :
    (g.gram r).toBilin' (path.cornerExceptional r i) (g.toricBoundary r (path.rayPosition u)) =
      path.rayIncidence u i := by
  rw [← path.coordinates_toric_ray r u, cornerExceptional, path.coordinates_pairing]
  simp [Finset.sum_ite_eq', mul_neg]

/-- Pairing a strict corner with any total-transform corner reads its incidence. -/
theorem pairing_corner_toric_corner {f g : Fan} (path : StarPath f g) (r : ℕ)
    (i j : Fin path.edges.length) :
    (g.gram r).toBilin' (path.cornerExceptional r j) (g.toricBoundary r (path.cornerPosition i)) =
      path.cornerIncidence i j - (if j = i then 1 else 0) := by
  rw [← path.coordinates_toric_corner r i, cornerExceptional, path.coordinates_pairing]
  simp [Finset.sum_ite_eq']

/-- The difference between a total transform and its final strict toric
generator is a nonnegative combination of toric generators. -/
theorem pullback_sub_toricBoundary_mem {f g : Fan} (path : StarPath f g) (r : ℕ)
    (M : AddSubmonoid (g.Coordinates r)) (h : ∀ u, g.toricBoundary r u ∈ M)
    (u : Fin f.rays.size) :
    path.pullback r (f.toricBoundary r u) - g.toricBoundary r (path.rayPosition u) ∈ M := by
  induction path with
  | nil f =>
    rw [pullback_apply, coordinates_nil]
    change f.toricBoundary r u - f.toricBoundary r u ∈ M
    rw [sub_self]
    exact M.zero_mem
  | @cons f g edge tail ih =>
    let k := f.starSubdivideInserted edge
    let c : ℤ := (if u = edge then 1 else 0) + (if u = finRotate f.rays.size edge then 1 else 0)
    have hcoef : 0 ≤ c := by dsimp only [c]; split_ifs <;> decide
    have inserted : tail.pullback r ((f.starSubdivide edge).toricBoundary r k) ∈ M := by
      simpa only [sub_add_cancel] using M.add_mem (ih M h k) (h (tail.rayPosition k))
    rw [pullback_cons, f.starPullback_toricBoundary, map_add, map_smul, rayPosition_cons, add_sub_right_comm]
    apply M.add_mem (ih M h (f.starSubdivideLift edge u))
    change c • tail.pullback r ((f.starSubdivide edge).toricBoundary r k) ∈ M
    rw [← Int.toNat_of_nonneg hcoef, natCast_zsmul]
    exact M.nsmul_mem inserted _

/-- Total transforms belong to every additive submonoid containing the toric generators. -/
theorem pullback_toricBoundary_mem {f g : Fan} (path : StarPath f g) (r : ℕ)
    (M : AddSubmonoid (g.Coordinates r)) (h : ∀ u, g.toricBoundary r u ∈ M)
    (u : Fin f.rays.size) : path.pullback r (f.toricBoundary r u) ∈ M := by
  simpa only [sub_add_cancel] using
    M.add_mem (path.pullback_sub_toricBoundary_mem r M h u) (h (path.rayPosition u))

/-- A functional nonnegative on toric generators takes no smaller value on the
total transform of a ray than on its strict transform. -/
theorem toricBoundary_le_pullback {f g : Fan} (path : StarPath f g) (r : ℕ)
    (L : g.Coordinates r →ₗ[ℤ] ℤ) (h : ∀ u, 0 ≤ L (g.toricBoundary r u))
    (u : Fin f.rays.size) :
    L (g.toricBoundary r (path.rayPosition u)) ≤ L (path.pullback r (f.toricBoundary r u)) := by
  have mem := path.pullback_sub_toricBoundary_mem r ((AddSubmonoid.nonneg ℤ).comap L.toAddMonoidHom) h u
  change 0 ≤ L (path.pullback r (f.toricBoundary r u) - g.toricBoundary r (path.rayPosition u)) at mem
  rw [map_sub, sub_nonneg] at mem
  exact mem

/-- Total-transform corners belong to every additive submonoid containing the toric generators. -/
theorem cornerExceptional_mem {f g : Fan} (path : StarPath f g) (r : ℕ)
    (M : AddSubmonoid (g.Coordinates r)) (h : ∀ u, g.toricBoundary r u ∈ M)
    (i : Fin path.edges.length) : path.cornerExceptional r i ∈ M := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [cornerExceptional_cons_zero]
      exact tail.pullback_toricBoundary_mem r M h _
    · rw [cornerExceptional_cons_succ]
      exact ih M h j

/-- Every total-transform corner is an orthogonal generator of square minus one. -/
theorem cornerExceptional_square {f g : Fan} (path : StarPath f g)
    (r : ℕ) (i : Fin path.edges.length) :
    (g.gram r).toBilin' (path.cornerExceptional r i) (path.cornerExceptional r i) = -1 := by
  simp only [cornerExceptional, coordinates_pairing, map_zero, zero_sub, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every total-transform corner dominates its final strict toric generator under such
a functional. -/
theorem toricBoundary_le_cornerExceptional {f g : Fan} (path : StarPath f g) (r : ℕ)
    (L : g.Coordinates r →ₗ[ℤ] ℤ) (h : ∀ u, 0 ≤ L (g.toricBoundary r u))
    (i : Fin path.edges.length) :
    L (g.toricBoundary r (path.cornerPosition i)) ≤ L (path.cornerExceptional r i) := by
  induction path with
  | nil => exact i.elim0
  | @cons f g edge tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [cornerExceptional_cons_zero]
      exact tail.toricBoundary_le_pullback r L h _
    · rw [cornerExceptional_cons_succ]
      exact ih L h j

/-- Every total-transform corner class has positive value under a functional
positive on the toric generators. -/
theorem positive_cornerExceptional {f g : Fan} (path : StarPath f g) (r : ℕ)
    (L : g.Coordinates r →ₗ[ℤ] ℤ) (h : ∀ u, 0 < L (g.toricBoundary r u))
    (i : Fin path.edges.length) : 0 < L (path.cornerExceptional r i) := by
  exact (h _).trans_le (path.toricBoundary_le_cornerExceptional r L (fun u => (h u).le) i)

end ClusterFactorization.Fan.StarPath

namespace ClusterFactorization.PresentationShape

/-- The total-transform exceptional classes at the corners and labels of a refinement. -/
def centerClass (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan) :
    (Fin path.edges.length ⊕ Fin p.labels.size) → p.LatticeCoordinates :=
  Sum.elim (path.cornerExceptional p.labels.size) p.exceptional

@[simp] theorem centerClass_inl (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (i : Fin path.edges.length) :
    p.centerClass path (.inl i) = path.cornerExceptional p.labels.size i := by
  unfold centerClass
  rfl

@[simp] theorem centerClass_inr (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (i : Fin p.labels.size) :
    p.centerClass path (.inr i) = p.exceptional i := by
  unfold centerClass
  rfl

/-- Total-transform center classes form an orthonormal negative family. -/
theorem centerClass_pairing (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (i j : Fin path.edges.length ⊕ Fin p.labels.size) :
    (p.fan.gram p.labels.size).toBilin' (p.centerClass path i) (p.centerClass path j) =
      if i = j then -1 else 0 := by
  have labelCoordinates (i : Fin p.labels.size) :
      (path.coordinates p.labels.size).symm (p.exceptional i) = (Pi.single (.inr i) 1, 0) := by
    rw [PresentationShape.exceptional, ← path.pullback_label p.labels.size i,
      Fan.StarPath.pullback_apply, LinearEquiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [centerClass_inl, centerClass_inl, path.pairing_cornerExceptional]
      by_cases h : i = j <;> simp [Fan.StarPath.cornerExceptional, h, eq_comm]
    | inr j =>
      simp [centerClass_inl, centerClass_inr, PresentationShape.exceptional, path.pairing_label,
        Fan.StarPath.cornerExceptional]
  | inr i =>
    cases j with
    | inl j =>
      simp [centerClass_inr, centerClass_inl, path.pairing_cornerExceptional, labelCoordinates]
    | inr j =>
      rw [centerClass_inr, centerClass_inr]
      -- The exceptional generator at each label reads the corresponding base coordinate.
      rw [show p.exceptional j = Pi.single (.inr j) 1 from rfl, path.pairing_label, labelCoordinates]
      simp only [Pi.single_apply, Sum.inr.injEq]
      by_cases h : i = j <;> simp [h, eq_comm]

/-- Intersection with a strict boundary ray created by a corner is its original
multiplicity minus the multiplicities of corners and labels incident to it. -/
theorem pairing_boundary_at_corner (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
    B x (p.boundaryClass (path.cornerPosition i)) =
      m i - (∑ j, m j * path.cornerIncidence i j) -
        ∑ k with p.labels[k] = path.cornerPosition i, B x (p.exceptional k) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
  let y := (path.coordinates p.labels.size).symm x
  have hx : path.coordinates p.labels.size y = x := (path.coordinates p.labels.size).apply_symm_apply x
  have hm (j : Fin path.edges.length) : m j = -y.2 j :=
    path.pairing_cornerExceptional p.labels.size x j
  have ht : B x (p.fan.toricBoundary p.labels.size (path.cornerPosition i)) =
      m i - ∑ j, m j * path.cornerIncidence i j := by
    simp only [hm]
    rw [← path.coordinates_toric_corner p.labels.size i, ← hx, Fan.StarPath.coordinates_pairing]
    simp only [map_zero, zero_sub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib]
    ring
  dsimp only
  rw [boundaryClass, map_sub, map_sum]
  exact congrArg (· - _) ht

/-- The strict transform of a base ray subtracts the multiplicities of all incident
corners and labels from its base intersection. -/
theorem pairing_boundary_at_base_ray (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (u : Fin f.rays.size) :
    let B := (p.fan.gram p.labels.size).toBilin'
    let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
    let base := ((path.coordinates p.labels.size).symm x).1
    B x (p.boundaryClass (path.rayPosition u)) =
      (f.gram p.labels.size).toBilin' base (f.toricBoundary p.labels.size u) -
        (∑ j, m j * path.rayIncidence u j) -
        ∑ i with p.labels[i] = path.rayPosition u, B x (p.exceptional i) := by
  let B := (p.fan.gram p.labels.size).toBilin'
  let m (j : Fin path.edges.length) := B x (path.cornerExceptional p.labels.size j)
  let y := (path.coordinates p.labels.size).symm x
  have hx : path.coordinates p.labels.size y = x := (path.coordinates p.labels.size).apply_symm_apply x
  have hm (j : Fin path.edges.length) : m j = -y.2 j :=
    path.pairing_cornerExceptional p.labels.size x j
  have ht : B x (p.fan.toricBoundary p.labels.size (path.rayPosition u)) =
      (f.gram p.labels.size).toBilin' y.1 (f.toricBoundary p.labels.size u) -
        ∑ j, m j * path.rayIncidence u j := by
    simp only [hm]
    rw [← path.coordinates_toric_ray p.labels.size u, ← hx, Fan.StarPath.coordinates_pairing]
    simp only [mul_neg, neg_mul]
  dsimp only
  rw [boundaryClass, map_sub, map_sum]
  exact congrArg (· - _) ht

end ClusterFactorization.PresentationShape

namespace ClusterFactorization

/-- Pair with either kind of total-transform exceptional class. -/
def centerMultiplicity (p : PresentationShape) {f : Fan} (path : Fan.StarPath f p.fan)
    (x : p.LatticeCoordinates) (c : Fin path.edges.length ⊕ Fin p.labels.size) : ℤ :=
  (p.fan.gram p.labels.size).toBilin' x (p.centerClass path c)

@[simp] theorem centerMultiplicity_corner (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (i : Fin path.edges.length) :
    centerMultiplicity p path x (.inl i) =
      (p.fan.gram p.labels.size).toBilin' x (path.cornerExceptional p.labels.size i) := by
  rw [centerMultiplicity, PresentationShape.centerClass_inl]

@[simp] theorem centerMultiplicity_label (p : PresentationShape) {f : Fan}
    (path : Fan.StarPath f p.fan) (x : p.LatticeCoordinates) (i : Fin p.labels.size) :
    centerMultiplicity p path x (.inr i) =
      (p.fan.gram p.labels.size).toBilin' x (p.exceptional i) := by
  rw [centerMultiplicity, PresentationShape.centerClass_inr]

end ClusterFactorization
