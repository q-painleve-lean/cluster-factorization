/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence
import ClusterFactorization.Data.Fin.Tuple.RemoveNth

/-! # Lattice coordinates for commuting subdivisions -/

public section

namespace ClusterFactorization.Fan

private theorem coefficients_on_lift_inserted (f : Fan) (j k : Fin f.rays.size) (h : k ≠ j)
    (a : Fin f.rays.size → ℤ) (m n : ℤ) :
    let g := f.starSubdivide j
    let l := f.starSubdivideLift j k
    g.starCoefficients l (f.starCoefficients j a m) n (g.starSubdivideInserted l) =
      a k + a (finRotate _ k) - n := by
  dsimp only
  rw [starCoefficients_inserted, starSubdivide_succ_lift _ _ _ h, starCoefficients_lift, starCoefficients_lift]

private theorem starCoefficients_comm (f : Fan) (j k : Fin f.rays.size) (h : j ≠ k)
    (a : Fin f.rays.size → ℤ) (m n : ℤ) :
    let p := f.starSubdivide j
    let q := f.starSubdivide k
    let k' := f.starSubdivideLift j k
    let j' := f.starSubdivideLift k j
    let cast := finCongr (congrArg (fun g : Fan => g.rays.size) (f.starSubdivide_comm j k h))
    ∀ i, p.starCoefficients k' (f.starCoefficients j a m) n i =
      q.starCoefficients j' (f.starCoefficients k a n) m (cast i) := by
  let p := f.starSubdivide j
  let q := f.starSubdivide k
  let k' := f.starSubdivideLift j k
  let j' := f.starSubdivideLift k j
  let q' := q.starSubdivide j'
  let swap := f.starSubdivide_comm j k h
  let cast := finCongr (congrArg (fun g : Fan => g.rays.size) swap)
  dsimp only
  intro i
  change p.starCoefficients k' (f.starCoefficients j a m) n i =
    q.starCoefficients j' (f.starCoefficients k a n) m (cast i)
  have index (i : Fin (p.starSubdivide k').rays.size) (l : Fin q'.rays.size)
      (same : (p.starSubdivide k').rays[i] = q'.rays[l]) : cast i = l := by
    exact q'.ray_index_injective ((rays_cast swap i).trans same)
  rcases p.starSubdivide_eq_inserted_or_lift k' i with rfl | ⟨l, rfl⟩
  · have hindex : cast (p.starSubdivideInserted k') = q.starSubdivideLift j' (f.starSubdivideInserted k) :=
      index _ _ ((f.starSubdivide_get_inserted_on_lift j k h.symm).trans
        ((q.starSubdivide_get_lift j' (f.starSubdivideInserted k)).trans
          (f.starSubdivide_get_inserted k)).symm)
    rw [hindex, starCoefficients_lift]
    exact (coefficients_on_lift_inserted f j k h.symm a m n).trans (f.starCoefficients_inserted k a n).symm
  · rcases f.starSubdivide_eq_inserted_or_lift j l with rfl | ⟨u, rfl⟩
    · have hindex : cast (p.starSubdivideLift k' (f.starSubdivideInserted j)) = q.starSubdivideInserted j' :=
        index _ _ (((p.starSubdivide_get_lift k' (f.starSubdivideInserted j)).trans
          (f.starSubdivide_get_inserted j)).trans (f.starSubdivide_get_inserted_on_lift k j h).symm)
      rw [hindex, starCoefficients_lift, starCoefficients_inserted]
      exact (coefficients_on_lift_inserted f k j h a n m).symm
    · have hindex : cast (p.starSubdivideLift k' (f.starSubdivideLift j u)) =
          q.starSubdivideLift j' (f.starSubdivideLift k u) :=
        index _ _ (((p.starSubdivide_get_lift k' (f.starSubdivideLift j u)).trans
          (f.starSubdivide_get_lift j u)).trans
          ((q.starSubdivide_get_lift j' (f.starSubdivideLift k u)).trans (f.starSubdivide_get_lift k u)).symm)
      rw [hindex, starCoefficients_lift, starCoefficients_lift, starCoefficients_lift, starCoefficients_lift]

/-- Swapping two distinct base stars swaps their two corner coordinates and preserves the
coordinates pulled back from the common base. -/
theorem starCoordinatesEquiv_comm (f : Fan) (j k : Fin f.rays.size) (h : j ≠ k)
    (r : ℕ) (x : f.Coordinates r) (m n : ℤ) :
    let p := f.starSubdivide j
    let q := f.starSubdivide k
    let k' := f.starSubdivideLift j k
    let j' := f.starSubdivideLift k j
    (f.starSubdivide_comm j k h ▸ p.starCoordinatesEquiv k' r (f.starCoordinatesEquiv j r (x, m), n) :
      (q.starSubdivide j').Coordinates r) =
      q.starCoordinatesEquiv j' r (f.starCoordinatesEquiv k r (x, n), m) := by
  let a (i : Fin f.rays.size) := (f.expand r x) (.inl i)
  let e (i : Fin r) := (f.expand r x) (.inr i)
  have hx : f.reduce r (Sum.elim a e) = x := f.reduce_expand r x
  dsimp only
  rw [← hx, ← neg_neg m, ← neg_neg n, starCoordinatesEquiv_coefficients, starCoordinatesEquiv_coefficients,
    starCoordinatesEquiv_coefficients, starCoordinatesEquiv_coefficients, reduce_cast]
  congr 1
  funext i
  cases i with
  | inl u =>
    let swap := f.starSubdivide_comm j k h
    let cast := finCongr (congrArg (fun g : Fan => g.rays.size) swap)
    have hh := starCoefficients_comm f j k h a (-m) (-n) (cast.symm u)
    change _ = (f.starSubdivide k).starCoefficients (f.starSubdivideLift k j)
      (f.starCoefficients k a (-n)) (-m) (cast (cast.symm u)) at hh
    rw [cast.apply_symm_apply] at hh
    exact hh
  | inr u => rfl


namespace StarPath

private theorem edges_castBase {f f' g : Fan} (h : f = f') (path : StarPath f g) :
    (h ▸ path : StarPath f' g).edges = path.edges := by
  cases h
  rfl

private theorem cornerPosition_castBase {f f' g : Fan} (h : f = f') (path : StarPath f g)
    (i : Fin (h ▸ path : StarPath f' g).edges.length) :
    (h ▸ path : StarPath f' g).cornerPosition i =
      path.cornerPosition (finCongr (congrArg List.length (edges_castBase h path)) i) := by
  subst f'
  rfl

private theorem coordinates_castBase {f f' g : Fan} (h : f = f') (path : StarPath f g)
    (r : ℕ) (x : f.Coordinates r) (m : Fin (h ▸ path : StarPath f' g).edges.length → ℤ) :
    (h ▸ path : StarPath f' g).coordinates r (h ▸ x, m) =
      path.coordinates r (x, m ∘ finCongr (congrArg List.length (edges_castBase h path)).symm) := by
  cases h
  rfl

private theorem pullback_castBase {f f' g : Fan} (h : f = f') (path : StarPath f g)
    (r : ℕ) (x : f.Coordinates r) :
    (h ▸ path : StarPath f' g).pullback r (h ▸ x) = path.pullback r x := by
  cases h
  rfl

/-- The pullback from the old base and, for an intact edge, the new orthogonal
corner coordinate are preserved by bringing a root to the front. -/
def Front.PreservesCoordinates {f g : Fan} {path : StarPath f g} {edge : Fin f.rays.size}
    (front : path.Front edge) (r : ℕ) (x : f.Coordinates r) (m : ℤ) : Prop :=
  match front with
  | .present tail => tail.pullback r (f.starPullback edge r x) = path.pullback r x
  | .intact position _ _ tail =>
    tail.pullback r (f.starCoordinatesEquiv edge r (x, m)) =
      g.starCoordinatesEquiv position r (path.pullback r x, m)

@[simp] theorem Front.present_preservesCoordinates {f g : Fan} {path : StarPath f g}
    {edge : Fin f.rays.size} (tail : StarPath (f.starSubdivide edge) g)
    (r : ℕ) (x : f.Coordinates r) (m : ℤ) :
    (Front.present tail : path.Front edge).PreservesCoordinates r x m ↔
      tail.pullback r (f.starPullback edge r x) = path.pullback r x := Iff.rfl

@[simp] theorem Front.intact_preservesCoordinates {f g : Fan} {path : StarPath f g}
    {edge : Fin f.rays.size} (position : Fin g.rays.size)
    (left : g.rays[position] = f.rays[edge]) (right : g.rays[finRotate _ position] = f.rays[finRotate _ edge])
    (tail : StarPath (f.starSubdivide edge) (g.starSubdivide position))
    (r : ℕ) (x : f.Coordinates r) (m : ℤ) :
    (Front.intact position left right tail : path.Front edge).PreservesCoordinates r x m ↔
      tail.pullback r (f.starCoordinatesEquiv edge r (x, m)) =
        g.starCoordinatesEquiv position r (path.pullback r x, m) := Iff.rfl

/-- Reordering or inserting a root preserves the base pullback and transports the new corner. -/
theorem front_coordinates {f g : Fan} (path : StarPath f g) (edge : Fin f.rays.size)
    (r : ℕ) (x : f.Coordinates r) (m : ℤ) : (path.front edge).PreservesCoordinates r x m := by
  unfold Front.PreservesCoordinates
  induction path with
  | nil => simp [StarPath.front]
  | @cons f g j tail ih =>
    by_cases h : j = edge
    · subst edge
      simp only [StarPath.front]
      exact (pullback_cons j tail r x).symm
    · let l := f.starSubdivideLift j edge
      let j' := f.starSubdivideLift edge j
      let swap := f.starSubdivide_comm j edge h
      have hc (a : ℤ) :
          (swap ▸ (f.starSubdivide j).starCoordinatesEquiv l r (f.starPullback j r x, a) :
            ((f.starSubdivide edge).starSubdivide j').Coordinates r) =
          (f.starSubdivide edge).starPullback j' r (f.starCoordinatesEquiv edge r (x, a)) := by
        simp only [starPullback_apply]
        exact f.starCoordinatesEquiv_comm j edge h r x 0 a
      have ht := ih l (f.starPullback j r x)
      simp only [StarPath.front, dite_eq_right h]
      generalize tail.front l = result at ht ⊢
      cases result with
      | present rest =>
        dsimp only at ht ⊢
        rw [pullback_cons, pullback_cons, starPullback_apply f edge r, ← hc 0, pullback_castBase]
        simpa only [starPullback_apply] using ht
      | intact position left right rest =>
        dsimp only at ht ⊢
        rw [pullback_cons, pullback_cons, ← hc m, pullback_castBase]
        exact ht

private theorem cornerExceptional_castBase {f f' g : Fan} (h : f = f') (path : StarPath f g)
    (r : ℕ) (i : Fin (h ▸ path : StarPath f' g).edges.length) :
    (h ▸ path : StarPath f' g).cornerExceptional r i =
      path.cornerExceptional r (finCongr (congrArg List.length (edges_castBase h path)) i) := by
  subst f'
  rfl

/-- Adding an intact root preserves the indices, strict rays and classes of all old centers. -/
theorem front_intact_retainedCorners {f g : Fan} (path : StarPath f g) (edge : Fin f.rays.size) :
    match path.front edge with
    | .present _ => True
    | .intact pos _ _ rest =>
      ∃ h : rest.edges.length = path.edges.length,
        (∀ i, rest.cornerPosition (finCongr h.symm i) =
          g.starSubdivideLift pos (path.cornerPosition i)) ∧
        (∀ r i, rest.cornerExceptional r (finCongr h.symm i) =
          g.starPullback pos r (path.cornerExceptional r i)) := by
  induction path with
  | nil f =>
    simp only [front]
    exact ⟨True.intro, fun i => i.elim0, fun _ i => i.elim0⟩
  | @cons f g j tail ih =>
    by_cases h : j = edge
    · subst edge
      simp [front]
    let l := f.starSubdivideLift j edge
    let j' := f.starSubdivideLift edge j
    let swap := f.starSubdivide_comm j edge h
    have htail := ih l
    have pull := tail.front_coordinates l
    simp only [front, dite_eq_right h]
    generalize tail.front l = branch at htail pull ⊢
    cases branch with
    | present _ => trivial
    | intact pos left right rest =>
      simp only [Front.intact_preservesCoordinates] at pull
      obtain ⟨hl, ray, exception⟩ := htail
      let adjusted : StarPath ((f.starSubdivide edge).starSubdivide j') (g.starSubdivide pos) := swap ▸ rest
      let e := congrArg List.length (edges_castBase swap rest)
      let hfull := congrArg Nat.succ (e.trans hl)
      let newPath := StarPath.cons j' adjusted
      have idx0 : finCongr hfull.symm (0 : Fin (tail.edges.length + 1)) =
          (0 : Fin (adjusted.edges.length + 1)) := Fin.ext rfl
      have idxS (i : Fin tail.edges.length) :
          finCongr hfull.symm i.succ = (finCongr (e.trans hl).symm i).succ := Fin.ext rfl
      have idxCast (i : Fin tail.edges.length) :
          finCongr e (finCongr (e.trans hl).symm i) = finCongr hl.symm i := Fin.ext rfl
      refine ⟨hfull, ?_, ?_⟩
      · intro i
        change newPath.cornerPosition (finCongr hfull.symm i) = _
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [idx0, cornerPosition_cons_zero, cornerPosition_cons_zero]
          apply (g.starSubdivide pos).ray_index_injective
          change (g.starSubdivide pos).rays[adjusted.rayPosition ((f.starSubdivide edge).starSubdivideInserted j')] =
            (g.starSubdivide pos).rays[g.starSubdivideLift pos (tail.rayPosition (f.starSubdivideInserted j))]
          rw [adjusted.rayPosition_ray, g.starSubdivide_get_lift, tail.rayPosition_ray,
            Fan.starSubdivide_get_inserted, Fan.starSubdivide_get_inserted]
          have advance := congrArg (fun u : Fin (f.starSubdivide edge).rays.size => (f.starSubdivide edge).rays[u])
            (f.starSubdivide_succ_lift edge j h)
          exact congrArg₂ (· + ·) (f.starSubdivide_get_lift edge j)
            (advance.trans (f.starSubdivide_get_lift edge (finRotate _ j)))
        · rw [idxS, cornerPosition_cons_succ, cornerPosition_cons_succ, cornerPosition_castBase, idxCast]
          exact ray i
      · intro r i
        change newPath.cornerExceptional r (finCongr hfull.symm i) = _
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [idx0, cornerExceptional_cons_zero, cornerExceptional_cons_zero]
          have comm :
              (swap ▸ (f.starSubdivide j).starPullback l r
                ((f.starSubdivide j).toricBoundary r (f.starSubdivideInserted j)) :
                ((f.starSubdivide edge).starSubdivide j').Coordinates r) =
              ((f.starSubdivide edge).starSubdivide j').toricBoundary r ((f.starSubdivide edge).starSubdivideInserted j') := by
            have val := f.starCoordinatesEquiv_comm j edge h r 0 1 0
            dsimp only at val
            have zero := (f.starCoordinatesEquiv edge r).map_zero
            change f.starCoordinatesEquiv edge r (0, 0) = 0 at zero
            rw [f.starCoordinatesEquiv_exceptional, ← Fan.starPullback_apply, zero] at val
            exact val.trans ((f.starSubdivide edge).starCoordinatesEquiv_exceptional j' r)
          change (swap ▸ rest : StarPath _ _).pullback r _ = _
          rw [← comm, pullback_castBase]
          have hp := pull r ((f.starSubdivide j).toricBoundary r (f.starSubdivideInserted j)) 0
          simpa only [← Fan.starPullback_apply] using hp
        · rw [idxS, cornerExceptional_cons_succ, cornerExceptional_cons_succ,
            cornerExceptional_castBase, idxCast]
          exact exception r i

/-- An added root does not change the incidence among the old centers and base rays. -/
theorem front_intact_retainedIncidences {f g : Fan} (path : StarPath f g) (edge : Fin f.rays.size) :
    match path.front edge with
    | .present _ => True
    | .intact _ _ _ rest =>
      ∃ h : rest.edges.length = path.edges.length,
        (∀ i j, rest.cornerIncidence (finCongr h.symm i) (finCongr h.symm j) = path.cornerIncidence i j) ∧
        (∀ u j, rest.rayIncidence (f.starSubdivideLift edge u) (finCongr h.symm j) = path.rayIncidence u j) := by
  have preserved := path.front_intact_retainedCorners edge
  generalize path.front edge = branch at preserved ⊢
  cases branch with
  | present _ => trivial
  | intact pos left right rest =>
    obtain ⟨h, position, exceptional⟩ := preserved
    let e := finCongr h.symm
    refine ⟨h, ?_, ?_⟩
    · intro i j
      have eq := g.starCoordinatesEquiv_pairing pos 0 (path.cornerExceptional 0 j, 0)
        (g.toricBoundary 0 (path.cornerPosition i), -g.starEndpointCoefficient pos (path.cornerPosition i))
      simp only [zero_mul, sub_zero] at eq
      rw [← g.starPullback_apply, g.starCoordinatesEquiv_strictToricBoundary,
        ← exceptional 0 j, ← position i, pairing_corner_toric_corner, pairing_corner_toric_corner] at eq
      change rest.cornerIncidence (e i) (e j) - (if e j = e i then 1 else 0) =
        path.cornerIncidence i j - (if j = i then 1 else 0) at eq
      simp only [e.injective.eq_iff] at eq
      exact (Int.sub_left_inj _).mp eq
    · intro u j
      have pos_eq : rest.rayPosition (f.starSubdivideLift edge u) =
          g.starSubdivideLift pos (path.rayPosition u) := by
        apply (g.starSubdivide pos).ray_index_injective
        change (g.starSubdivide pos).rays[rest.rayPosition (f.starSubdivideLift edge u)] =
          (g.starSubdivide pos).rays[g.starSubdivideLift pos (path.rayPosition u)]
        rw [rest.rayPosition_ray, f.starSubdivide_get_lift, g.starSubdivide_get_lift, path.rayPosition_ray]
      have eq := g.starCoordinatesEquiv_pairing pos 0 (path.cornerExceptional 0 j, 0)
        (g.toricBoundary 0 (path.rayPosition u), -g.starEndpointCoefficient pos (path.rayPosition u))
      simp only [zero_mul, sub_zero] at eq
      rwa [← g.starPullback_apply, g.starCoordinatesEquiv_strictToricBoundary,
        ← exceptional 0 j, ← pos_eq, pairing_corner_toric_ray, pairing_corner_toric_ray] at eq

/-- If the base ray has no incident corners, the following edge is intact.
After bringing its new root first, no other corner meets that ray. -/
theorem front_intact_of_no_incidence {f g : Fan} (path : StarPath f g) (u : Fin f.rays.size)
    (absent : ∀ c, path.rayIncidence u c = 0) :
    (match path.front u with
      | .present _ => False
      | .intact _ _ _ rest => ∀ c, rest.rayIncidence (f.starSubdivideLift u u) c = 0) := by
  induction path with
  | nil =>
    intro c
    exact c.elim0
  | @cons f g edge tail ih =>
    have hz := absent 0
    rw [rayIncidence_cons_zero] at hz
    have ends (h : u = edge ∨ u = finRotate _ edge) : False :=
      ((f.starEndpointCoefficient_ne_zero_iff edge u).mpr h) hz
    have h : edge ≠ u := fun h => ends (.inl h.symm)
    let l := f.starSubdivideLift edge u
    let j' := f.starSubdivideLift u edge
    let u' := f.starSubdivideLift u u
    have ht (c : Fin tail.edges.length) : tail.rayIncidence l c = 0 := by
      simpa only [rayIncidence_cons_succ] using absent c.succ
    have hi := ih l ht
    have first : (f.starSubdivide u).starEndpointCoefficient j' u' = 0 := by
      by_contra nz
      rcases ((f.starSubdivide u).starEndpointCoefficient_ne_zero_iff j' u').mp nz with left | right
      · exact ends (.inl ((f.starSubdivideLift_injective u) left))
      · have hs := f.starSubdivide_succ_lift u edge h
        change u' = finRotate _ (f.starSubdivideLift u edge) at right
        rw [hs] at right
        exact ends (.inr ((f.starSubdivideLift_injective u) right))
    let swap := f.starSubdivide_comm edge u h
    have lifts :
        finCongr (congrArg (fun g : Fan => g.rays.size) swap)
          ((f.starSubdivide edge).starSubdivideLift l l) =
          (f.starSubdivide u).starSubdivideLift j' u' := by
      apply (f.starSubdivide u).starSubdivide j' |>.ray_index_injective
      exact (rays_cast swap _).trans
        (((f.starSubdivide edge).starSubdivide_get_lift l l).trans
          ((f.starSubdivide_get_lift edge u).trans
            (((f.starSubdivide u).starSubdivide_get_lift j' u').trans
              (f.starSubdivide_get_lift u u)).symm))
    have transport {x y z : Fan} (eq : x = y) (rest : StarPath x z) (v : Fin x.rays.size)
        (none : ∀ c, rest.rayIncidence v c = 0) :
        ∀ c, (eq ▸ rest : StarPath y z).rayIncidence
          (finCongr (congrArg (fun g : Fan => g.rays.size) eq) v) c = 0 := by
      cases eq
      exact none
    simp only [StarPath.front, dite_eq_right h]
    generalize tail.front l = next at hi ⊢
    cases next with
    | present _ => exact hi.elim
    | intact pos left right rest =>
      dsimp only at hi ⊢
      intro c
      have continued := transport swap rest ((f.starSubdivide edge).starSubdivideLift l l) hi
      rw [lifts] at continued
      refine Fin.cases ?_ (fun j => ?_) c
      · simpa only [rayIncidence_cons_zero] using first
      · simpa only [rayIncidence_cons_succ] using continued j

/-- Moving the selected proper corner to the front gives a new base and the same
coordinate splitting. The remaining corners keep their relative order. -/
structure CornerFirst {f g : Fan} (path : StarPath f g) (c : Fin path.edges.length) where
  /-- The first edge to subdivide in the reordered path. -/
  edge : Fin f.rays.size
  /-- The subdivisions after taking the selected corner first. -/
  remaining : StarPath (f.starSubdivide edge) g
  length_eq : remaining.edges.length + 1 = path.edges.length
  ray_eq : g.rays[path.cornerPosition c] = f.rays[edge] + f.rays[finRotate _ edge]
  incidence_eq : ∀ u, path.rayIncidence u c = f.starEndpointCoefficient edge u
  remainingPositions_eq :
    remaining.cornerPosition = (finCongr length_eq.symm c).removeNth (path.cornerPosition ∘ finCongr length_eq)
  coordinates_eq : ∀ (r : ℕ) (x : f.Coordinates r) (m : Fin path.edges.length → ℤ),
    path.coordinates r (x, m) = remaining.coordinates r
      (f.starCoordinatesEquiv edge r (x, m c),
        (finCongr length_eq.symm c).removeNth (m ∘ finCongr length_eq))

/-- A path that starts with the selected corner already has the required splitting. -/
def CornerFirst.head {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) : CornerFirst (StarPath.cons edge tail) 0 := by
  refine ⟨edge, tail, rfl, ?_, rayIncidence_cons_zero edge tail, ?_, ?_⟩
  · simpa only [cornerPosition_cons_zero] using
      (tail.rayPosition_ray (f.starSubdivideInserted edge)).trans (f.starSubdivide_get_inserted edge)
  · change tail.cornerPosition = (0 : Fin (tail.edges.length + 1)).removeNth
      ((StarPath.cons edge tail).cornerPosition ∘ finCongr rfl)
    rw [Fin.removeNth_zero]
    exact funext (fun j => (cornerPosition_cons_succ edge tail j).symm)
  · intro r x m
    rw [coordinates_cons]
    change tail.coordinates r (_, _) = tail.coordinates r
      (_, (0 : Fin (tail.edges.length + 1)).removeNth (m ∘ finCongr rfl))
    rw [Fin.removeNth_zero]
    rfl

@[simp] theorem CornerFirst.head_edge {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) : (CornerFirst.head edge tail).edge = edge := by
  rfl

private theorem CornerFirst.prepend_positions {f g : Fan} (first edge : Fin f.rays.size)
    (distinct : edge ≠ first) {tail : StarPath (f.starSubdivide first) g} {c : Fin tail.edges.length}
    (result : CornerFirst tail c)
    (swap : (f.starSubdivide first).starSubdivide result.edge =
      (f.starSubdivide edge).starSubdivide (f.starSubdivideLift edge first)) :
    let j := f.starSubdivideLift edge first
    let shifted : StarPath ((f.starSubdivide edge).starSubdivide j) g := swap ▸ result.remaining
    let len := congrArg List.length (edges_castBase swap result.remaining)
    let shorter := (congrArg Nat.succ len).trans result.length_eq
    (StarPath.cons j shifted).cornerPosition =
      (finCongr (congrArg Nat.succ shorter).symm c.succ).removeNth
        ((StarPath.cons first tail).cornerPosition ∘ finCongr (congrArg Nat.succ shorter)) := by
  intro j shifted len shorter
  rw [Fin.removeNth_succ_finCongr shorter c]
  simp only [cornerPosition_cons_succ]
  rw [Fin.removeNth_finCongr len result.length_eq c, ← result.remainingPositions_eq]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [cornerPosition_cons_zero, Fin.cons_zero]
    apply g.ray_index_injective
    calc
      _ = ((f.starSubdivide edge).starSubdivide j).rays[(f.starSubdivide edge).starSubdivideInserted j] :=
        shifted.rayPosition_ray _
      _ = f.rays[first] + f.rays[finRotate _ first] :=
        f.starSubdivide_get_inserted_on_lift edge first distinct.symm
      _ = _ := ((tail.rayPosition_ray _).trans (f.starSubdivide_get_inserted first)).symm
  · simp only [cornerPosition_cons_succ, Fin.cons_succ, Function.comp_apply]
    exact cornerPosition_castBase swap result.remaining i

-- The equality of base fans is written with the selected edge of the recursive result.
-- Substitute the lift equality to apply the square in the original fan.
private theorem starCoordinatesEquiv_comm_of_lift {f : Fan} (first edge : Fin f.rays.size)
    (distinct : edge ≠ first) (lifted : Fin (f.starSubdivide first).rays.size)
    (lift_eq : f.starSubdivideLift first edge = lifted)
    (swap : (f.starSubdivide first).starSubdivide lifted =
      (f.starSubdivide edge).starSubdivide (f.starSubdivideLift edge first))
    (r : ℕ) (x : f.Coordinates r) (m n : ℤ) :
    (swap ▸ (f.starSubdivide first).starCoordinatesEquiv lifted r
      (f.starCoordinatesEquiv first r (x, m), n) :
        ((f.starSubdivide edge).starSubdivide (f.starSubdivideLift edge first)).Coordinates r) =
      (f.starSubdivide edge).starCoordinatesEquiv (f.starSubdivideLift edge first) r
        (f.starCoordinatesEquiv edge r (x, n), m) := by
  subst lifted
  exact f.starCoordinatesEquiv_comm first edge distinct.symm r x m n

private theorem CornerFirst.prepend_coordinates {f g : Fan} (first edge : Fin f.rays.size)
    (distinct : edge ≠ first) {tail : StarPath (f.starSubdivide first) g} {c : Fin tail.edges.length}
    (result : CornerFirst tail c) (lift_eq : f.starSubdivideLift first edge = result.edge)
    (swap : (f.starSubdivide first).starSubdivide result.edge =
      (f.starSubdivide edge).starSubdivide (f.starSubdivideLift edge first))
    (r : ℕ) (x : f.Coordinates r) (m : Fin (StarPath.cons first tail).edges.length → ℤ) :
    let j := f.starSubdivideLift edge first
    let shifted : StarPath ((f.starSubdivide edge).starSubdivide j) g := swap ▸ result.remaining
    let len := congrArg List.length (edges_castBase swap result.remaining)
    let shorter := (congrArg Nat.succ len).trans result.length_eq
    (StarPath.cons first tail).coordinates r (x, m) =
      (StarPath.cons j shifted).coordinates r
        (f.starCoordinatesEquiv edge r (x, m c.succ),
          (finCongr (congrArg Nat.succ shorter).symm c.succ).removeNth
            (m ∘ finCongr (congrArg Nat.succ shorter))) := by
  intro j shifted len shorter
  rw [Fin.removeNth_succ_finCongr shorter c m, coordinates_cons first, coordinates_cons j]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [result.coordinates_eq, ← starCoordinatesEquiv_comm_of_lift first edge distinct result.edge
    lift_eq swap r x (m 0) (m c.succ), coordinates_castBase,
    Fin.removeNth_finCongr len result.length_eq c (fun i => m i.succ)]
  congr 1

/-- Prepending a subdivision at a different edge keeps the proper corner available.
Commuting the two subdivisions retains the original first corner and the order of the tail. -/
private def CornerFirst.prepend {f g : Fan} (first : Fin f.rays.size)
    {tail : StarPath (f.starSubdivide first) g} {c : Fin tail.edges.length}
    (result : CornerFirst tail c)
    (disjoint : tail.rayIncidence (f.starSubdivideInserted first) c = 0) :
    CornerFirst (StarPath.cons first tail) c.succ := by
  let next := f.starSubdivide first
  let inserted := f.starSubdivideInserted first
  have noEndpoint : ¬ (inserted = result.edge ∨ inserted = finRotate _ result.edge) := by
    intro endpoint
    exact ((next.starEndpointCoefficient_ne_zero_iff result.edge inserted).mpr endpoint)
      ((result.incidence_eq inserted).symm.trans disjoint)
  have old : result.edge ≠ inserted := fun eq => noEndpoint (.inl eq.symm)
  let checked := f.unstarSubdivide_starSubdivide first
  let edge := unstarSubdivideIndex inserted checked result.edge old
  have lift_eq : f.starSubdivideLift first edge = result.edge :=
    (f.unstarSubdivideLift_starSubdivide first edge).symm.trans
      (unstarSubdivideLift_index checked result.edge old)
  have distinct : edge ≠ first := by
    intro eq
    apply noEndpoint
    right
    rw [← lift_eq, eq, f.starSubdivide_succ_edge first]
  let j := f.starSubdivideLift edge first
  have swap : next.starSubdivide result.edge = (f.starSubdivide edge).starSubdivide j := by
    rw [← lift_eq]
    exact f.starSubdivide_comm first edge distinct.symm
  let shifted : StarPath ((f.starSubdivide edge).starSubdivide j) g := swap ▸ result.remaining
  have len := congrArg List.length (edges_castBase swap result.remaining)
  have shorter := (congrArg Nat.succ len).trans result.length_eq
  refine ⟨edge, StarPath.cons j shifted, congrArg Nat.succ shorter, ?_, ?_,
    result.prepend_positions first edge distinct swap,
    result.prepend_coordinates first edge distinct lift_eq swap⟩
  · have endpointSum := congrArg (fun k : Fin next.rays.size =>
      next.rays[k] + next.rays[finRotate _ k]) lift_eq.symm
    simpa only [cornerPosition_cons_succ] using
      result.ray_eq.trans (endpointSum.trans (f.starSubdivide_endpointSum_lift first edge distinct))
  · intro u
    rw [rayIncidence_cons_succ, result.incidence_eq, ← lift_eq]
    exact f.starEndpointCoefficient_lift first edge u distinct

/-- Recover a proper corner as the first subdivision, with its exact coordinate transport. -/
def cornerFirst {f g : Fan} (path : StarPath f g) :
    (c : Fin path.edges.length) → (∀ i, path.cornerIncidence i c = 0) → CornerFirst path c :=
  match path with
  | .nil _ => fun c _ => c.elim0
  | @cons f g first tail => fun c proper => by
    refine (Fin.cases (motive := fun c =>
      (∀ i, (StarPath.cons first tail).cornerIncidence i c = 0) →
        CornerFirst (StarPath.cons first tail) c) ?_ ?_ c) proper
    · exact fun _ => .head first tail
    · intro c hc
      have htail (i) : tail.cornerIncidence i c = 0 := by
        simpa only [cornerIncidence_cons_succ_succ] using hc i.succ
      have disjoint : tail.rayIncidence (f.starSubdivideInserted first) c = 0 := by
        simpa only [cornerIncidence_cons_zero_succ] using hc 0
      exact (cornerFirst tail c htail).prepend first disjoint
termination_by structural path

namespace CornerFirst

variable {f g : Fan} {path : StarPath f g} {c : Fin path.edges.length} (result : CornerFirst path c)

/-- Read the original index of a corner other than the one moved to the front. -/
def remainingIndex (i : Fin result.remaining.edges.length) : Fin path.edges.length :=
  finCongr result.length_eq ((finCongr result.length_eq.symm c).succAbove i)

/-- Each retained corner has the same strict ray at the corresponding old position. -/
theorem remainingCornerPosition (j : Fin result.remaining.edges.length) :
    result.remaining.cornerPosition j = path.cornerPosition (result.remainingIndex j) :=
  congrFun result.remainingPositions_eq j

theorem remainingIndex_injective : Function.Injective result.remainingIndex :=
  (finCongr result.length_eq).injective.comp Fin.succAbove_right_injective

theorem remainingIndex_ne (i : Fin result.remaining.edges.length) : result.remainingIndex i ≠ c := by
  intro h
  have hh := congrArg (finCongr result.length_eq).symm h
  change (finCongr result.length_eq).symm
    (finCongr result.length_eq ((finCongr result.length_eq.symm c).succAbove i)) =
      finCongr result.length_eq.symm c at hh
  rw [Equiv.symm_apply_apply] at hh
  exact Fin.succAbove_ne _ _ hh

theorem exists_remainingIndex {j : Fin path.edges.length} (h : j ≠ c) :
    ∃ i, result.remainingIndex i = j := by
  let e := finCongr result.length_eq
  have hn : e.symm j ≠ e.symm c := fun eq => h (e.symm.injective eq)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hn
  exact ⟨i, (congrArg e hi).trans (e.apply_symm_apply j)⟩

/-- Separate the selected corner from a sum over all original corner positions. -/
theorem sum_remaining {A : Type*} [AddCommMonoid A] (m : Fin path.edges.length → A) :
    (∑ i, m i) = m c + ∑ i : Fin result.remaining.edges.length, m (result.remainingIndex i) := by
  let e := finCongr result.length_eq
  rw [← Equiv.sum_comp e m]
  change (∑ i, (m ∘ e) i) = _
  rw [Fin.sum_univ_succAbove (m ∘ e) (e.symm c)]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, remainingIndex]
  rfl

/-- Pullback from the original base factors through the first subdivision. -/
theorem pullback_eq (r : ℕ) (x : f.Coordinates r) :
    path.pullback r x = result.remaining.pullback r (f.starPullback result.edge r x) := by
  rw [path.pullback_apply, result.coordinates_eq, result.remaining.pullback_apply,
    f.starPullback_apply]
  rfl

/-- The selected exceptional class becomes the total transform of its inserted ray on the new base. -/
theorem cornerExceptional_eq (r : ℕ) :
    path.cornerExceptional r c = result.remaining.pullback r
      ((f.starSubdivide result.edge).toricBoundary r (f.starSubdivideInserted result.edge)) := by
  unfold StarPath.cornerExceptional
  rw [result.coordinates_eq, result.remaining.pullback_apply, ite_eq_left rfl, f.starCoordinatesEquiv_exceptional]
  congr 1
  apply Prod.ext
  · rfl
  · funext i
    change (if result.remainingIndex i = c then (1 : ℤ) else 0) = 0
    exact ite_eq_right (result.remainingIndex_ne i)

/-- The remaining exceptional classes are unchanged under their induced indexing. -/
theorem remainingExceptional_eq (r : ℕ) (i : Fin result.remaining.edges.length) :
    path.cornerExceptional r (result.remainingIndex i) = result.remaining.cornerExceptional r i := by
  unfold StarPath.cornerExceptional
  rw [result.coordinates_eq, ite_eq_right (Ne.symm (result.remainingIndex_ne i))]
  have hz : f.starCoordinatesEquiv result.edge r (0, 0) = 0 :=
    (f.starCoordinatesEquiv result.edge r).map_zero
  rw [hz]
  congr 1
  apply Prod.ext
  · rfl
  · funext j
    change (if result.remainingIndex j = result.remainingIndex i then (1 : ℤ) else 0) =
      if j = i then 1 else 0
    simp only [result.remainingIndex_injective.eq_iff]

/-- Removing the selected first corner preserves incidences between the retained corners. -/
theorem remainingCornerIncidence (i j : Fin result.remaining.edges.length) :
    result.remaining.cornerIncidence i j =
      path.cornerIncidence (result.remainingIndex i) (result.remainingIndex j) := by
  have h := path.pairing_corner_toric_corner 0 (result.remainingIndex i) (result.remainingIndex j)
  rw [result.remainingExceptional_eq, ← result.remainingCornerPosition,
    result.remaining.pairing_corner_toric_corner] at h
  simp only [result.remainingIndex_injective.eq_iff] at h
  exact (Int.sub_left_inj _).mp h

/-- Reindex the selected corner first, retaining the relative order of all others. -/
def headIndex : Fin path.edges.length ≃ Fin (result.remaining.edges.length + 1) :=
  ((finCongr result.length_eq.symm).trans (finSuccEquiv' (finCongr result.length_eq.symm c))).trans
    (finSuccEquiv result.remaining.edges.length).symm

@[simp] theorem headIndex_selected : result.headIndex c = 0 := by
  unfold headIndex
  rw [Equiv.trans_apply, Equiv.trans_apply, finSuccEquiv'_at, finSuccEquiv_symm_none]

@[simp] theorem headIndex_remaining (j : Fin result.remaining.edges.length) :
    result.headIndex (result.remainingIndex j) = j.succ := by
  unfold headIndex remainingIndex
  rw [Equiv.trans_apply, Equiv.trans_apply]
  have eq : finCongr result.length_eq.symm
      (finCongr result.length_eq ((finCongr result.length_eq.symm c).succAbove j)) =
    (finCongr result.length_eq.symm c).succAbove j := Fin.ext rfl
  rw [eq, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]

end CornerFirst

end StarPath

end ClusterFactorization.Fan
