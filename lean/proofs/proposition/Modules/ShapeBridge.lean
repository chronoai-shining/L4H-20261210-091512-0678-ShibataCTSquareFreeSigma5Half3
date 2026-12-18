import Target
import FourModel

open private ShibataQuaternaryCartesian.shapeWithFuel from FourModel
open private ShibataQuaternaryCartesian.leftmostMinimum from FourModel
open private ShibataCTSquareFreeSigma5Half3_shapeAux from Target

namespace CartesianSquareFree

def lift (x : Fin 4) : Fin 5 := ⟨x.val, by have := x.isLt; omega⟩

theorem lift_injective : Function.Injective lift := by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z : Fin 5 => z.val) h

theorem lift_min (x y : Fin 4) : lift (min x y) = min (lift x) (lift y) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left (show lift x ≤ lift y from h)]
  · have h' : y ≤ x := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (show lift y ≤ lift x from h')]

theorem fold_min_acc (w : List (Fin 4)) (a b : Fin 4) :
    w.foldl min (min a b) = min a (w.foldl min b) := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih =>
    simp only [List.foldl_cons]
    rw [min_assoc,ih]

theorem minimum_val (a : Fin 4) (w : List (Fin 4)) :
    (ShibataQuaternaryCartesian.leftmostMinimum a w).1 = w.foldl min a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [ShibataQuaternaryCartesian.leftmostMinimum]
    simp only [List.foldl_cons, fold_min_acc, ← ih b]
    split
    · rename_i h
      rw [min_eq_left h]
    · rename_i h
      rw [min_eq_right (le_of_not_ge h)]

theorem minimum_idx (a : Fin 4) (w : List (Fin 4)) :
    (ShibataQuaternaryCartesian.leftmostMinimum a w).2 = (a::w).idxOf (w.foldl min a) := by
  induction w generalizing a with
  | nil => simp [ShibataQuaternaryCartesian.leftmostMinimum]
  | cons b w ih =>
    let m := ShibataQuaternaryCartesian.leftmostMinimum b w
    have hm : m.1 = w.foldl min b := minimum_val _ _
    have hidx : m.2 = (b::w).idxOf m.1 := by rw [hm]; exact ih b
    rw [ShibataQuaternaryCartesian.leftmostMinimum]
    change (if a ≤ m.1 then (a,0) else (m.1,m.2+1)).2 = _
    simp only [List.foldl_cons, fold_min_acc,← hm]
    split
    · rename_i h
      rw [min_eq_left h]
      simp
    · rename_i h
      rw [min_eq_right (le_of_not_ge h),List.idxOf_cons_ne _ (ne_of_gt (lt_of_not_ge h)), hidx]

theorem fold_min_lift (w : List (Fin 4)) (a : Fin 4) :
    (w.map lift).foldl min (lift a) = lift (w.foldl min a) := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [← lift_min, ih]

theorem idx_lift (w : List (Fin 4)) (a : Fin 4) :
    (w.map lift).idxOf (lift a) = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x=a
    · subst x
      simp
    · rw [List.map_cons,List.idxOf_cons_ne _ (fun he => h (lift_injective he)),
        List.idxOf_cons_ne _ h, ih]

def convert : ShibataCTSquareFreeSigma5Half3_Shape → ShibataQuaternaryCartesian.Shape
  | .empty => .empty
  | .node l r => .node (convert l) (convert r)

theorem shapeAux_bridge (fuel : ℕ) (w : List (Fin 4)) :
    convert (ShibataCTSquareFreeSigma5Half3_shapeAux fuel (w.map lift)) =
      ShibataQuaternaryCartesian.shapeWithFuel fuel w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      simp only [List.map_cons,ShibataCTSquareFreeSigma5Half3_shapeAux,
        ShibataQuaternaryCartesian.shapeWithFuel,convert,fold_min_lift]
      rw [← List.map_cons,idx_lift,← minimum_idx]
      congr 1
      · rw [← List.map_take,ih]
      · rw [← List.map_drop,ih]

theorem shape_bridge (w : List (Fin 4)) :
    convert (ShibataCTSquareFreeSigma5Half3_shape (w.map lift)) =
      ShibataQuaternaryCartesian.shape w := by
  unfold ShibataCTSquareFreeSigma5Half3_shape ShibataQuaternaryCartesian.shape
  rw [List.length_map,shapeAux_bridge]

theorem factor_bridge (w : ℕ → Fin 4) (i h : ℕ) :
    ShibataCTSquareFreeSigma5Half3_factor (lift ∘ w) i h =
      (ShibataQuaternaryCartesian.factor w i h).map lift := by
  simp [ShibataCTSquareFreeSigma5Half3_factor,ShibataQuaternaryCartesian.factor,List.map_ofFn,Function.comp_def]

end CartesianSquareFree
