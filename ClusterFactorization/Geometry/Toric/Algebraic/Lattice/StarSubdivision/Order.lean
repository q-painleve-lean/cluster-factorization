/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.StarSubdivision.Order
public import ClusterFactorization.Geometry.Toric.Algebraic.Lattice.StarSubdivision.Incidence

/-! # Lattice coordinates for commuting subdivisions -/

public section

namespace ClusterFactorization.Fan

private theorem rays_cast {p q : Fan} (h : p = q) (i : Fin p.rays.size) :
    q.rays[finCongr (congrArg (fun f : Fan => f.rays.size) h) i] = p.rays[i] := by
  cases h
  rfl

private theorem reduce_cast {p q : Fan} (h : p = q) (r : ℕ)
    (a : Fin p.rays.size → ℤ) (e : Fin r → ℤ) :
    (h ▸ p.reduce r (Sum.elim a e) : q.Coordinates r) =
      q.reduce r (Sum.elim (fun i => a (finCongr (congrArg (fun f : Fan => f.rays.size) h).symm i)) e) := by
  cases h
  rfl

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
@[expose] def Front.PreservesCoordinates {f g : Fan} {path : StarPath f g} {edge : Fin f.rays.size}
    (front : path.Front edge) (r : ℕ) (x : f.Coordinates r) (m : ℤ) : Prop :=
  match front with
  | .present tail => tail.pullback r (f.starPullback edge r x) = path.pullback r x
  | .intact position _ _ tail =>
    tail.pullback r (f.starCoordinatesEquiv edge r (x, m)) =
      g.starCoordinatesEquiv position r (path.pullback r x, m)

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
      dsimp only [Front.PreservesCoordinates] at pull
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

private theorem removeNth_zero_transport {α : Type*} {n : ℕ} (m : Fin (n + 1) → α) :
    (0 : Fin (n + 1)).removeNth (m ∘ finCongr rfl) = fun i => m i.succ := by
  rw [Fin.removeNth_zero]
  rfl

private theorem removeNth_succ_transport {α : Type*} {n N : ℕ} (h : n + 1 = N)
    (c : Fin N) (m : Fin (N + 1) → α) :
    let H := congrArg Nat.succ h
    (finCongr H.symm c.succ).removeNth (m ∘ finCongr H) =
      Fin.cons (m 0) ((finCongr h.symm c).removeNth ((fun i => m i.succ) ∘ finCongr h)) := by
  cases h
  change m ∘ c.succ.succAbove = Fin.cons (m 0) (c.removeNth (fun i => m i.succ))
  conv_lhs => rw [← Fin.cons_self_tail m]
  exact Fin.cons_comp_succ_succAbove (m 0) (fun i => m i.succ) c

private theorem removeNth_transport {α : Type*} {m n N : ℕ} (e : m = n) (h : n + 1 = N)
    (i : Fin N) (a : Fin N → α) :
    let H := (congrArg Nat.succ e).trans h
    (finCongr H.symm i).removeNth (a ∘ finCongr H) =
      ((finCongr h.symm i).removeNth (a ∘ finCongr h)) ∘ finCongr e := by
  cases e
  rfl

/-- Moving the selected proper corner to the front gives a new base and the same
coordinate splitting. The remaining corners keep their relative order. -/
structure CornerFirst {f g : Fan} (path : StarPath f g) (c : Fin path.edges.length) where
  edge : Fin f.rays.size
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
    rw [removeNth_zero_transport]
    exact funext (fun j => (cornerPosition_cons_succ edge tail j).symm)
  · intro r x m
    rw [coordinates_cons]
    change tail.coordinates r (_, _) = tail.coordinates r
      (_, (0 : Fin (tail.edges.length + 1)).removeNth (m ∘ finCongr rfl))
    rw [removeNth_zero_transport]

@[simp] theorem CornerFirst.head_edge {f g : Fan} (edge : Fin f.rays.size)
    (tail : StarPath (f.starSubdivide edge) g) : (CornerFirst.head edge tail).edge = edge := by
  rfl

/-- Recover a proper corner as the first subdivision, with its exact coordinate transport. -/
def cornerFirst {f g : Fan} (path : StarPath f g) :
    (c : Fin path.edges.length) → (∀ i, path.cornerIncidence i c = 0) → CornerFirst path c :=
  match path with
  | .nil _ => fun c _ => c.elim0
  | @cons f g first tail => fun c proper => by
    let next := f.starSubdivide first
    let inserted := f.starSubdivideInserted first
    let lift := f.starSubdivideLift first
    refine (Fin.cases (motive := fun c =>
      (∀ i, (StarPath.cons first tail).cornerIncidence i c = 0) →
        CornerFirst (StarPath.cons first tail) c) ?_ ?_ c) proper
    · exact fun _ => .head first tail
    · intro c hc
      have htail (i) : tail.cornerIncidence i c = 0 := by
        simpa only [cornerIncidence_cons_succ_succ] using hc i.succ
      let result := cornerFirst tail c htail
      have hzero : tail.rayIncidence inserted c = 0 := by
        simpa only [cornerIncidence_cons_zero_succ] using hc 0
      rw [result.incidence_eq] at hzero
      have hleft : result.edge ≠ inserted := by
        intro h
        unfold Fan.starEndpointCoefficient at hzero
        rw [ite_eq_left h.symm] at hzero
        split at hzero <;> omega
      have hright : finRotate next.rays.size result.edge ≠ inserted := by
        intro h
        unfold Fan.starEndpointCoefficient at hzero
        rw [ite_eq_left h.symm] at hzero
        split at hzero <;> omega
      let cast := finCongr (f.starSubdivide_size first)
      let edge := first.predAbove (cast result.edge)
      have hEdge : lift edge = result.edge := by
        apply cast.injective
        have hskip : cast result.edge ≠ first.succ := by
          intro h
          apply hleft
          exact cast.injective (h.trans (cast.apply_symm_apply first.succ).symm)
        change cast (cast.symm (first.succ.succAbove edge)) = cast result.edge
        rw [cast.apply_symm_apply]
        exact Fin.succ_succAbove_predAbove hskip
      have he : edge ≠ first := by
        intro h
        apply hright
        rw [← hEdge, h]
        exact f.starSubdivide_succ_edge first
      have hNext : finRotate next.rays.size result.edge = lift (finRotate f.rays.size edge) := by
        rw [← hEdge]
        exact f.starSubdivide_succ_lift first edge he
      let j' := f.starSubdivideLift edge first
      let swap := f.starSubdivide_comm first edge (Ne.symm he)
      have swap' : next.starSubdivide result.edge = (f.starSubdivide edge).starSubdivide j' := by
        rw [← hEdge]
        exact swap
      let shifted : StarPath ((f.starSubdivide edge).starSubdivide j') g := swap' ▸ result.remaining
      let rest := StarPath.cons j' shifted
      have len : shifted.edges.length = result.remaining.edges.length :=
        congrArg List.length (edges_castBase swap' result.remaining)
      let shorter : shifted.edges.length + 1 = tail.edges.length :=
        (congrArg Nat.succ len).trans result.length_eq
      refine ⟨edge, rest, congrArg Nat.succ shorter, ?_, fun u => ?_, ?_, fun r x m => ?_⟩
      · simp only [cornerPosition_cons_succ]
        calc
          _ = next.rays[result.edge] + next.rays[finRotate next.rays.size result.edge] := result.ray_eq
          _ = next.rays[lift edge] + next.rays[lift (finRotate _ edge)] :=
            congrArg₂ (· + ·) (congrArg (fun j : Fin next.rays.size => next.rays[j]) hEdge.symm)
              (congrArg (fun j : Fin next.rays.size => next.rays[j]) hNext)
          _ = _ := congrArg₂ (· + ·) (f.starSubdivide_get_lift first edge)
            (f.starSubdivide_get_lift first (finRotate _ edge))
      · let v := result.edge
        have hInc : tail.rayIncidence (lift u) c = next.starEndpointCoefficient v (lift u) :=
          result.incidence_eq (lift u)
        rw [rayIncidence_cons_succ, hInc]
        have hl : lift u = v ↔ u = edge := by
          change lift u = result.edge ↔ _
          rw [← hEdge]
          exact (f.starSubdivideLift_injective first).eq_iff
        have hr : lift u = finRotate next.rays.size v ↔ u = finRotate _ edge := by
          change lift u = finRotate _ result.edge ↔ _
          rw [hNext]
          exact (f.starSubdivideLift_injective first).eq_iff
        simp only [Fan.starEndpointCoefficient, hl, hr]
      · change rest.cornerPosition = (finCongr (congrArg Nat.succ shorter).symm c.succ).removeNth
          ((StarPath.cons first tail).cornerPosition ∘ finCongr (congrArg Nat.succ shorter))
        rw [removeNth_succ_transport shorter c]
        simp only [cornerPosition_cons_succ]
        rw [removeNth_transport len result.length_eq c, ← result.remainingPositions_eq]
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [rest, cornerPosition_cons_zero, Fin.cons_zero]
          apply g.ray_index_injective
          change g.rays[shifted.rayPosition ((f.starSubdivide edge).starSubdivideInserted j')] =
            g.rays[tail.rayPosition (f.starSubdivideInserted first)]
          rw [shifted.rayPosition_ray, tail.rayPosition_ray, Fan.starSubdivide_get_inserted,
            Fan.starSubdivide_get_inserted]
          have advance := congrArg (fun u : Fin (f.starSubdivide edge).rays.size => (f.starSubdivide edge).rays[u])
            (f.starSubdivide_succ_lift edge first (Ne.symm he))
          exact congrArg₂ (· + ·) (f.starSubdivide_get_lift edge first)
            (advance.trans (f.starSubdivide_get_lift edge (finRotate _ first)))
        · simp only [rest, cornerPosition_cons_succ, Fin.cons_succ, Function.comp_apply]
          exact cornerPosition_castBase swap' result.remaining i
      · change (StarPath.cons first tail).coordinates r (x, m) =
          (StarPath.cons j' shifted).coordinates r
            (f.starCoordinatesEquiv edge r (x, m c.succ),
              (finCongr (congrArg Nat.succ shorter).symm c.succ).removeNth
                (m ∘ finCongr (congrArg Nat.succ shorter)))
        rw [removeNth_succ_transport shorter c m, coordinates_cons first, coordinates_cons j']
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [result.coordinates_eq]
        have hswap (lifted : Fin next.rays.size) (hv : lift edge = lifted)
            (eq : next.starSubdivide lifted = (f.starSubdivide edge).starSubdivide j') :
            (eq ▸ next.starCoordinatesEquiv lifted r
                (f.starCoordinatesEquiv first r (x, m 0), m c.succ) :
                ((f.starSubdivide edge).starSubdivide j').Coordinates r) =
              (f.starSubdivide edge).starCoordinatesEquiv j' r
                (f.starCoordinatesEquiv edge r (x, m c.succ), m 0) := by
          subst lifted
          exact f.starCoordinatesEquiv_comm first edge (Ne.symm he) r x (m 0) (m c.succ)
        rw [← hswap result.edge hEdge swap', coordinates_castBase,
          removeNth_transport len result.length_eq c (fun i => m i.succ)]
        congr 1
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
