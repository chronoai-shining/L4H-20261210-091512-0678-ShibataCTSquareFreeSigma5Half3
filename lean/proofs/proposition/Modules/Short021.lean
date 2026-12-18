import MorphismData

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

theorem short_test_021_0 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 0 h.val) ≠
      shape (factor (triple 0 2 1) (0+h.val) h.val) := by decide

theorem short_test_021_1 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 1 h.val) ≠
      shape (factor (triple 0 2 1) (1+h.val) h.val) := by decide

theorem short_test_021_2 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 2 h.val) ≠
      shape (factor (triple 0 2 1) (2+h.val) h.val) := by decide

theorem short_test_021_3 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 3 h.val) ≠
      shape (factor (triple 0 2 1) (3+h.val) h.val) := by decide

theorem short_test_021_4 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 4 h.val) ≠
      shape (factor (triple 0 2 1) (4+h.val) h.val) := by decide

theorem short_test_021_5 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 5 h.val) ≠
      shape (factor (triple 0 2 1) (5+h.val) h.val) := by decide

theorem short_test_021_6 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 6 h.val) ≠
      shape (factor (triple 0 2 1) (6+h.val) h.val) := by decide

theorem short_test_021_7 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 7 h.val) ≠
      shape (factor (triple 0 2 1) (7+h.val) h.val) := by decide

theorem short_test_021_8 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 8 h.val) ≠
      shape (factor (triple 0 2 1) (8+h.val) h.val) := by decide

theorem short_test_021_9 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 9 h.val) ≠
      shape (factor (triple 0 2 1) (9+h.val) h.val) := by decide

theorem short_test_021_10 :
    ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) 10 h.val) ≠
      shape (factor (triple 0 2 1) (10+h.val) h.val) := by decide

theorem short_triple_021 :
    ∀ r : Fin 11, ∀ h : Fin 12, 3 ≤ h.val → shape (factor (triple 0 2 1) r.val h.val) ≠
      shape (factor (triple 0 2 1) (r.val+h.val) h.val) := by
  intro r
  fin_cases r
  · exact short_test_021_0
  · exact short_test_021_1
  · exact short_test_021_2
  · exact short_test_021_3
  · exact short_test_021_4
  · exact short_test_021_5
  · exact short_test_021_6
  · exact short_test_021_7
  · exact short_test_021_8
  · exact short_test_021_9
  · exact short_test_021_10

end CartesianSquareFree
