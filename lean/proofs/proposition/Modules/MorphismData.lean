import ShapeLemmas
import ThueMorse

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

def code (s : Fin 3) (j : Fin 11) : Fin 4 :=
  (![![0,2,3,3,1,1,0,0,3,2,1],
      ![0,0,1,2,1,2,0,2,3,2,1],
      ![0,0,1,1,0,3,0,3,3,2,1]] : Fin 3 → Fin 11 → Fin 4) s j

def encoded (v : ℕ → Fin 3) (i : ℕ) : Fin 4 :=
  code (v (i/11)) ⟨i%11, Nat.mod_lt _ (by decide)⟩

def triple (a b c : Fin 3) : ℕ → Fin 4 :=
  encoded (fun i => if i=0 then a else if i=1 then b else c)

theorem factor_length (v : ℕ → Fin 4) (i h : ℕ) :
    (factor v i h).length = h := by simp [factor]

theorem factor_atIdx (v : ℕ → Fin 4) (i h j : ℕ) (hj : j < h) :
    atIdx (factor v i h) j = v (i+j) := by
  simp [atIdx, factor, List.getD_eq_getElem?_getD, hj]

theorem triple_factor (v : ℕ → Fin 3) (i h : ℕ) (hh : i%11+h ≤ 33) :
    factor (encoded v) i h =
      factor (triple (v (i/11)) (v (i/11+1)) (v (i/11+2))) (i%11) h := by
  unfold factor
  congr 1
  funext j
  unfold triple encoded
  have hq : (i+j.val)/11 = i/11 + (i%11+j.val)/11 := by omega
  have hr : (i+j.val)%11 = (i%11+j.val)%11 := by omega
  have hbound : (i%11+j.val)/11 < 3 := by have := j.isLt; omega
  have hcases : (i%11+j.val)/11=0 ∨ (i%11+j.val)/11=1 ∨
      (i%11+j.val)/11=2 := by omega
  have hfin : (⟨(i+j.val)%11,Nat.mod_lt _ (by decide)⟩ : Fin 11) =
      ⟨(i%11+j.val)%11,Nat.mod_lt _ (by decide)⟩ := Fin.ext hr
  rw [hfin,hq]
  rcases hcases with hh0 | hh1 | hh2
  · simp only [hh0, Nat.add_zero, ite_true]
  · simp only [hh1, Nat.one_ne_zero, ite_false, ite_true]
  · simp only [hh2, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]

end CartesianSquareFree
