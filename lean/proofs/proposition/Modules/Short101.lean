import MorphismData

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

theorem short_test_101_0 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 0 h.val) ≠
      shape (factor (triple 1 0 1) (0+h.val) h.val) := by decide

theorem short_test_101_1 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 1 h.val) ≠
      shape (factor (triple 1 0 1) (1+h.val) h.val) := by decide

theorem short_test_101_2 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 2 h.val) ≠
      shape (factor (triple 1 0 1) (2+h.val) h.val) := by decide

theorem short_test_101_3 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 3 h.val) ≠
      shape (factor (triple 1 0 1) (3+h.val) h.val) := by decide

theorem short_test_101_4 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 4 h.val) ≠
      shape (factor (triple 1 0 1) (4+h.val) h.val) := by decide

theorem short_test_101_5 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 5 h.val) ≠
      shape (factor (triple 1 0 1) (5+h.val) h.val) := by decide

theorem short_test_101_6 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 6 h.val) ≠
      shape (factor (triple 1 0 1) (6+h.val) h.val) := by decide

theorem short_test_101_7 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 7 h.val) ≠
      shape (factor (triple 1 0 1) (7+h.val) h.val) := by decide

theorem short_test_101_8 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 8 h.val) ≠
      shape (factor (triple 1 0 1) (8+h.val) h.val) := by decide

theorem short_test_101_9 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 9 h.val) ≠
      shape (factor (triple 1 0 1) (9+h.val) h.val) := by decide

theorem short_test_101_10 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) 10 h.val) ≠
      shape (factor (triple 1 0 1) (10+h.val) h.val) := by decide

theorem short_triple_101 :
    ∀ r : Fin 11, ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 1 0 1) r.val h.val) ≠
      shape (factor (triple 1 0 1) (r.val+h.val) h.val) := by
  intro r
  fin_cases r
  · exact short_test_101_0
  · exact short_test_101_1
  · exact short_test_101_2
  · exact short_test_101_3
  · exact short_test_101_4
  · exact short_test_101_5
  · exact short_test_101_6
  · exact short_test_101_7
  · exact short_test_101_8
  · exact short_test_101_9
  · exact short_test_101_10

end CartesianSquareFree
