import MorphismData

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

theorem short_test_212_0 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 0 h.val) ≠
      shape (factor (triple 2 1 2) (0+h.val) h.val) := by decide

theorem short_test_212_1 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 1 h.val) ≠
      shape (factor (triple 2 1 2) (1+h.val) h.val) := by decide

theorem short_test_212_2 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 2 h.val) ≠
      shape (factor (triple 2 1 2) (2+h.val) h.val) := by decide

theorem short_test_212_3 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 3 h.val) ≠
      shape (factor (triple 2 1 2) (3+h.val) h.val) := by decide

theorem short_test_212_4 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 4 h.val) ≠
      shape (factor (triple 2 1 2) (4+h.val) h.val) := by decide

theorem short_test_212_5 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 5 h.val) ≠
      shape (factor (triple 2 1 2) (5+h.val) h.val) := by decide

theorem short_test_212_6 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 6 h.val) ≠
      shape (factor (triple 2 1 2) (6+h.val) h.val) := by decide

theorem short_test_212_7 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 7 h.val) ≠
      shape (factor (triple 2 1 2) (7+h.val) h.val) := by decide

theorem short_test_212_8 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 8 h.val) ≠
      shape (factor (triple 2 1 2) (8+h.val) h.val) := by decide

theorem short_test_212_9 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 9 h.val) ≠
      shape (factor (triple 2 1 2) (9+h.val) h.val) := by decide

theorem short_test_212_10 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) 10 h.val) ≠
      shape (factor (triple 2 1 2) (10+h.val) h.val) := by decide

theorem short_triple_212 :
    ∀ r : Fin 11, ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 2 1 2) r.val h.val) ≠
      shape (factor (triple 2 1 2) (r.val+h.val) h.val) := by
  intro r
  fin_cases r
  · exact short_test_212_0
  · exact short_test_212_1
  · exact short_test_212_2
  · exact short_test_212_3
  · exact short_test_212_4
  · exact short_test_212_5
  · exact short_test_212_6
  · exact short_test_212_7
  · exact short_test_212_8
  · exact short_test_212_9
  · exact short_test_212_10

end CartesianSquareFree
