import Target
import Morphism
import MorphismLong
import ShapeBridge

open CartesianSquareFree
open ShibataQuaternaryCartesian

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨lift ∘ encoded ternary, ?_⟩
  intro i h hh he
  rw [factor_bridge, factor_bridge] at he
  have he4 := congrArg convert he
  rw [shape_bridge, shape_bridge] at he4
  by_cases hs : h ≤ 11
  · have hn : ∀ n, ternary n ≠ ternary (n+1) := by
      intro n he
      apply ternary_square_free 1 (by decide) n
      intro j hj
      have hj0 : j=0 := by omega
      subst j
      simpa using he
    exact encoded_short hn i h hh hs he4
  · exact encoded_long ternary ternary_square_free i h (by omega) he4
