import MorphismData

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

theorem short_test_010_0 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 0 h.val) ≠
      shape (factor (triple 0 1 0) (0+h.val) h.val) := by decide

theorem short_test_010_1 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 1 h.val) ≠
      shape (factor (triple 0 1 0) (1+h.val) h.val) := by decide

theorem short_test_010_2 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 2 h.val) ≠
      shape (factor (triple 0 1 0) (2+h.val) h.val) := by decide

theorem short_test_010_3 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 3 h.val) ≠
      shape (factor (triple 0 1 0) (3+h.val) h.val) := by decide

theorem short_test_010_4 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 4 h.val) ≠
      shape (factor (triple 0 1 0) (4+h.val) h.val) := by decide

theorem short_test_010_5 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 5 h.val) ≠
      shape (factor (triple 0 1 0) (5+h.val) h.val) := by decide

theorem short_test_010_6 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 6 h.val) ≠
      shape (factor (triple 0 1 0) (6+h.val) h.val) := by decide

theorem short_test_010_7 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 7 h.val) ≠
      shape (factor (triple 0 1 0) (7+h.val) h.val) := by decide

theorem short_test_010_8 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 8 h.val) ≠
      shape (factor (triple 0 1 0) (8+h.val) h.val) := by decide

theorem short_test_010_9 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 9 h.val) ≠
      shape (factor (triple 0 1 0) (9+h.val) h.val) := by decide

theorem short_test_010_10 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) 10 h.val) ≠
      shape (factor (triple 0 1 0) (10+h.val) h.val) := by decide

theorem short_triple_010 :
    ∀ r : Fin 11, ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 1 0) r.val h.val) ≠
      shape (factor (triple 0 1 0) (r.val+h.val) h.val) := by
  intro r
  fin_cases r
  · exact short_test_010_0
  · exact short_test_010_1
  · exact short_test_010_2
  · exact short_test_010_3
  · exact short_test_010_4
  · exact short_test_010_5
  · exact short_test_010_6
  · exact short_test_010_7
  · exact short_test_010_8
  · exact short_test_010_9
  · exact short_test_010_10

end CartesianSquareFree
