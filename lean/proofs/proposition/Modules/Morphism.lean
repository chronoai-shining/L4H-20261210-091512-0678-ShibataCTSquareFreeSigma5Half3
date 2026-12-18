import Short010
import Short012
import Short020
import Short021
import Short101
import Short102
import Short120
import Short121
import Short201
import Short202
import Short210
import Short212

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

theorem short_certificate :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 11, ∀ h : Fin 12,
      3 ≤ h.val → shape (factor (triple a b c) r.val h.val) ≠
        shape (factor (triple a b c) (r.val+h.val) h.val) := by
  intro a b c ha hb
  fin_cases a <;> fin_cases b <;> fin_cases c
  · contradiction
  · contradiction
  · contradiction
  · exact short_triple_010
  · contradiction
  · exact short_triple_012
  · exact short_triple_020
  · exact short_triple_021
  · contradiction
  · contradiction
  · exact short_triple_101
  · exact short_triple_102
  · contradiction
  · contradiction
  · contradiction
  · exact short_triple_120
  · exact short_triple_121
  · contradiction
  · contradiction
  · exact short_triple_201
  · exact short_triple_202
  · exact short_triple_210
  · contradiction
  · exact short_triple_212
  · contradiction
  · contradiction
  · contradiction

theorem encoded_short {v : ℕ → Fin 3} (hv : ∀ i, v i ≠ v (i+1))
    (i h : ℕ) (hh : 3 ≤ h) (hh' : h ≤ 11) :
    shape (factor (encoded v) i h) ≠ shape (factor (encoded v) (i+h) h) := by
  let q := i/11
  let r : Fin 11 := ⟨i%11, Nat.mod_lt _ (by decide)⟩
  let z : Fin 12 := ⟨h,by omega⟩
  let w := triple (v q) (v (q+1)) (v (q+2))
  have hcert := short_certificate (v q) (v (q+1)) (v (q+2)) (hv q) (hv (q+1)) r z hh
  intro he
  apply hcert
  have h₁ := triple_factor v i (2*h) (by omega)
  -- Both halves are slices of the common two-factor word.
  have htake (f : ℕ → Fin 4) (a : ℕ) :
      (factor f a (2*h)).take h = factor f a h := by
    apply List.ext_getElem
    · simp [factor_length]; omega
    · intro j hj hj'
      rw [List.getElem_take]
      simp [factor, List.getElem_ofFn]
  have hdrop (f : ℕ → Fin 4) (a : ℕ) :
      (factor f a (2*h)).drop h = factor f (a+h) h := by
    apply List.ext_getElem
    · simp [factor_length]; omega
    · intro j hj hj'
      rw [List.getElem_drop]
      simp [factor, List.getElem_ofFn, Nat.add_assoc]
  have ht := congrArg (List.take h) h₁
  have hd := congrArg (List.drop h) h₁
  rw [htake,htake] at ht
  rw [hdrop,hdrop] at hd
  rw [← ht,← hd]
  exact he

end CartesianSquareFree
