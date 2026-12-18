import Mathlib

/-
The four-letter model is reproduced from the Lean4Human topic
L4H-20261210-091332-00C6-ShibataCartesianTree3PlusFourLetter, Target.lean,
commit 9b1026b1d9add1531f0e315bb626df1b7fbd8b83, under Apache-2.0.
The separate five-letter target is used through the verified bridge.
-/

/-- An unlabeled binary tree with ordered left and right children. -/
inductive ShibataQuaternaryCartesian.Shape where
  | empty
  | node (left right : ShibataQuaternaryCartesian.Shape)
deriving DecidableEq

/-- The minimum letter and its leftmost index in a nonempty list. -/
private def ShibataQuaternaryCartesian.leftmostMinimum :
    Fin 4 → List (Fin 4) → Fin 4 × Nat
  | headLetter, [] => (headLetter, 0)
  | headLetter, nextLetter :: rest =>
      let (letter, index) := ShibataQuaternaryCartesian.leftmostMinimum nextLetter rest
      if headLetter ≤ letter then (headLetter, 0) else (letter, index + 1)

/-- The initial fuel is the factor length and decreases at each split. -/
private def ShibataQuaternaryCartesian.shapeWithFuel :
    Nat → List (Fin 4) → ShibataQuaternaryCartesian.Shape
  | 0, _ => ShibataQuaternaryCartesian.Shape.empty
  | Nat.succ _, [] => ShibataQuaternaryCartesian.Shape.empty
  | Nat.succ fuel, headLetter :: rest =>
      let letters := headLetter :: rest
      let root := (ShibataQuaternaryCartesian.leftmostMinimum headLetter rest).2
      ShibataQuaternaryCartesian.Shape.node
        (ShibataQuaternaryCartesian.shapeWithFuel fuel (letters.take root))
        (ShibataQuaternaryCartesian.shapeWithFuel fuel (letters.drop (root + 1)))

def ShibataQuaternaryCartesian.shape
    (letters : List (Fin 4)) : ShibataQuaternaryCartesian.Shape :=
  ShibataQuaternaryCartesian.shapeWithFuel letters.length letters

def ShibataQuaternaryCartesian.factor
    (w : Nat → Fin 4) (start length : Nat) : List (Fin 4) :=
  List.ofFn (fun offset : Fin length => w (start + offset.val))
