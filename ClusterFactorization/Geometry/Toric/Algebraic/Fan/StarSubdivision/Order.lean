/-
Copyright (c) 2026 The ClusterFactorization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ClusterFactorization contributors
-/

module

public import ClusterFactorization.Geometry.Toric.Algebraic.Fan.Refinement

/-! # Moving the first subdivision of a cone to the front of a star path -/

public section

namespace ClusterFactorization.Fan

/-- The list representation of a star inserts the endpoint sum immediately after its tail. -/
theorem starSubdivide_toList (f : Fan) (j : Fin f.rays.size) :
    (f.starSubdivide j).rays.toList =
      f.rays.toList.insertIdx (j.val + 1) (f.rays[j] + f.rays[finRotate _ j]) := by
  apply List.ext_getElem
  · have h : j.val + 1 ≤ f.rays.toList.length := by
      rw [Array.length_toList]
      exact j.isLt
    rw [Array.length_toList, f.starSubdivide_size, List.length_insertIdx_of_le_length h,
      Array.length_toList]
  · intro i ha hb
    let u : Fin (f.starSubdivide j).rays.size := ⟨i, by simpa only [Array.length_toList] using ha⟩
    rcases f.starSubdivide_eq_inserted_or_lift j u with he | ⟨l, he⟩
    · have hi : i = j.val + 1 := (congrArg Fin.val he).trans (f.starSubdivideInserted_val j)
      subst i
      rw [Array.getElem_toList, List.getElem_insertIdx_self]
      exact f.starSubdivide_get_inserted j
    · have hi : i = (if l.val ≤ j.val then l.val else l.val + 1) :=
        (congrArg Fin.val he).trans (f.starSubdivideLift_val j l)
      by_cases hl : l.val ≤ j.val
      · have hidx : i = l.val := hi.trans (ite_eq_left hl)
        have hlt : i < j.val + 1 := by omega
        rw [Array.getElem_toList, List.getElem_insertIdx_of_lt hlt, Array.getElem_toList]
        have hb : i < f.rays.size := by omega
        have helem : f.rays[l.val]'l.isLt = f.rays[i]'hb :=
          congrArg (fun k : Fin f.rays.size => f.rays[k.val]'k.isLt)
            (show l = (⟨i, hb⟩ : Fin f.rays.size) from Fin.ext hidx.symm)
        exact ((congrArg (fun k : Fin (f.starSubdivide j).rays.size =>
          (f.starSubdivide j).rays[k.val]'k.isLt) he).trans (f.starSubdivide_get_lift j l)).trans helem
      · have hidx : i = l.val + 1 := hi.trans (ite_eq_right hl)
        have hlt : j.val + 1 < i := by omega
        rw [Array.getElem_toList, List.getElem_insertIdx_of_gt hlt, Array.getElem_toList]
        have hd : i - 1 = l.val := by omega
        have ha : l.val < f.rays.size := l.isLt
        have hb : i - 1 < f.rays.size := by omega
        have helem : f.rays[l.val]'ha = f.rays[i - 1]'hb :=
          congrArg (fun k : Fin f.rays.size => f.rays[k.val]'k.isLt)
            (show l = (⟨i - 1, hb⟩ : Fin f.rays.size) from Fin.ext hd.symm)
        exact ((congrArg (fun k : Fin (f.starSubdivide j).rays.size =>
          (f.starSubdivide j).rays[k.val]'k.isLt) he).trans (f.starSubdivide_get_lift j l)).trans helem

/-- Lifting an edge through a subdivision at another edge preserves its endpoint sum. -/
theorem starSubdivide_endpointSum_lift (f : Fan) (j k : Fin f.rays.size) (h : k ≠ j) :
    let g := f.starSubdivide j
    let l := f.starSubdivideLift j k
    g.rays[l] + g.rays[finRotate _ l] = f.rays[k] + f.rays[finRotate _ k] := by
  let g := f.starSubdivide j
  let l := f.starSubdivideLift j k
  have hs := f.starSubdivide_succ_lift j k h
  have hh := congrArg (fun i : Fin g.rays.size => g.rays[i.val]'i.isLt) hs
  exact congrArg₂ (· + ·) (f.starSubdivide_get_lift j k)
    (hh.trans (f.starSubdivide_get_lift j (finRotate _ k)))

/-- An earlier split of a different edge leaves this edge's inserted vector unchanged. -/
theorem starSubdivide_get_inserted_on_lift (f : Fan) (j k : Fin f.rays.size) (h : k ≠ j) :
    let g := f.starSubdivide j
    let l := f.starSubdivideLift j k
    (g.starSubdivide l).rays[g.starSubdivideInserted l] = f.rays[k] + f.rays[finRotate _ k] := by
  dsimp only
  rw [starSubdivide_get_inserted]
  exact f.starSubdivide_endpointSum_lift j k h

private theorem starSubdivide_comm_of_lt (f : Fan) (j k : Fin f.rays.size) (h : j < k) :
    (f.starSubdivide j).starSubdivide (f.starSubdivideLift j k) =
      (f.starSubdivide k).starSubdivide (f.starSubdivideLift k j) := by
  apply Fan.ext
  apply Array.toList_inj.mp
  rw [(f.starSubdivide j).starSubdivide_toList, (f.starSubdivide k).starSubdivide_toList,
    f.starSubdivide_toList j, f.starSubdivide_toList k,
    f.starSubdivide_endpointSum_lift j k (ne_of_gt h), f.starSubdivide_endpointSum_lift k j (ne_of_lt h),
    f.starSubdivideLift_val, f.starSubdivideLift_val]
  have hj : j.val ≤ k.val := h.le
  have hk : ¬ k.val ≤ j.val := not_le_of_gt h
  rw [ite_eq_right hk, ite_eq_left hj]
  exact List.insertIdx_comm _ _ (Nat.succ_le_succ hj)
    (by rw [Array.length_toList]; exact k.isLt)

/-- Two distinct base edges can be subdivided in either order, with the same terminal ray indices. -/
theorem starSubdivide_comm (f : Fan) (j k : Fin f.rays.size) (h : j ≠ k) :
    (f.starSubdivide j).starSubdivide (f.starSubdivideLift j k) =
      (f.starSubdivide k).starSubdivide (f.starSubdivideLift k j) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact f.starSubdivide_comm_of_lt j k hlt
  · exact (f.starSubdivide_comm_of_lt k j hgt).symm

/-- A path either already subdivides the chosen base edge or leaves it intact at its endpoint.
In the latter case the path after a new star on that intact edge is also supplied. -/
inductive StarPath.Front {f g : Fan} (path : StarPath f g) (edge : Fin f.rays.size) : Type
  | present (tail : StarPath (f.starSubdivide edge) g)
  | intact (position : Fin g.rays.size)
      (left : g.rays[position] = f.rays[edge])
      (right : g.rays[finRotate _ position] = f.rays[finRotate _ edge])
      (tail : StarPath (f.starSubdivide edge) (g.starSubdivide position))

/-- Recover an existing root star first, or identify the exact edge to subdivide to add it. -/
@[expose] def StarPath.front {f g : Fan} (path : StarPath f g) :
    (edge : Fin f.rays.size) → StarPath.Front path edge :=
  match path with
  | .nil f => fun edge => .intact edge rfl rfl (.nil (f.starSubdivide edge))
  | @cons f _ j tail => fun edge => by
    by_cases h : j = edge
    · subst edge
      exact .present tail
    · let l := f.starSubdivideLift j edge
      let j' := f.starSubdivideLift edge j
      have swap := f.starSubdivide_comm j edge h
      exact match tail.front l with
      | .present rest => .present (.cons j' (swap ▸ rest))
      | .intact pos left right rest =>
        have hs := f.starSubdivide_succ_lift j edge (Ne.symm h)
        have he := congrArg (fun i : Fin (f.starSubdivide j).rays.size =>
          (f.starSubdivide j).rays[i.val]'i.isLt) hs
        .intact pos (left.trans (f.starSubdivide_get_lift j edge))
          (right.trans (he.trans (f.starSubdivide_get_lift j (finRotate _ edge))))
          (.cons j' (swap ▸ rest))

end ClusterFactorization.Fan
