import Mathlib

namespace CartesianSquareFree

def tm (n : ℕ) : Bool :=
  if h : n = 0 then false else
    if n % 2 = 0 then tm (n/2) else !(tm (n/2))
termination_by n
decreasing_by all_goals omega

theorem tm_even (n : ℕ) : tm (2*n) = tm n := by
  by_cases h : n = 0
  · simp [h]
  · rw [tm]
    have hn : 2*n ≠ 0 := by omega
    simp [hn, show 2*n/2=n by omega]

theorem tm_odd (n : ℕ) : tm (2*n+1) = !(tm n) := by
  rw [tm]
  have h1 : 2*n+1 ≠ 0 := by omega
  have h2 : (2*n+1)%2 ≠ 0 := by omega
  have h3 : (2*n+1)/2 = n := by omega
  simp only [h1, dite_false, h2, ite_false, h3]

theorem even_adj_ne {n : ℕ} (h : n % 2 = 0) : tm n ≠ tm (n+1) := by
  have he : n = 2*(n/2) := by omega
  nth_rw 1 2 [he]
  rw [tm_even, tm_odd]
  cases tm (n/2) <;> decide

theorem adjacent_equal_imp_odd {n : ℕ} (h : tm n = tm (n+1)) : n % 2 = 1 := by
  by_contra! hn
  have hn' : n%2=0 := by omega
  exact even_adj_ne hn' h

theorem tm_no_overlap (p : ℕ) (hp : 0 < p) (i : ℕ) :
    ¬ ∀ j : ℕ, j ≤ p → tm (i+j) = tm (i+p+j) := by
  induction p using Nat.strong_induction_on generalizing i with
  | h p ih =>
    intro he
    by_cases even : p % 2 = 0
    · let q := p/2
      have pq : p = 2*q := by omega
      have hq : 0 < q := by omega
      have hlt : q < p := by omega
      apply ih q hlt hq (i/2)
      intro j hj
      have h := he (2*j) (by omega)
      by_cases ei : i % 2 = 0
      · have h1 : i+2*j = 2*(i/2+j) := by omega
        have h2 : i+p+2*j = 2*(i/2+q+j) := by omega
        rw [h1,h2,tm_even,tm_even] at h
        exact h
      · have h1 : i+2*j = 2*(i/2+j)+1 := by omega
        have h2 : i+p+2*j = 2*(i/2+q+j)+1 := by omega
        rw [h1,h2,tm_odd,tm_odd] at h
        simpa using h
    · have odd : p % 2 = 1 := by omega
      have alt : ∀ j : ℕ, j < p → tm (i+j) ≠ tm (i+j+1) := by
        intro j hj hab
        have h1 := adjacent_equal_imp_odd hab
        have h2 : tm (i+p+j) = tm (i+p+j+1) := by
          rw [← he j (by omega), show i+p+j+1=i+p+(j+1) by omega,
              ← he (j+1) (by omega)]
          simpa [Nat.add_assoc] using hab
        have h3 := adjacent_equal_imp_odd h2
        omega
      have altEnd : ∀ j : ℕ, j ≤ p →
          tm (i+j) = if j%2=0 then tm i else !(tm i) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          have hn := alt j (by omega)
          have h := ih (by omega)
          have hb : tm (i+j+1) = !(tm (i+j)) := by
            cases ha : tm (i+j) <;> cases hc : tm (i+j+1) <;> simp [ha,hc] at hn ⊢
          rw [show i+(j+1)=i+j+1 by omega, hb, h]
          by_cases hj2 : j%2=0
          · have hh : (j+1)%2≠0 := by omega
            simp [hj2,hh]
          · have hh : (j+1)%2=0 := by omega
            simp [hj2,hh]
      have hend := altEnd p le_rfl
      have horig := he 0 (by omega)
      simp only [Nat.add_zero] at horig
      simp only [even, ite_false] at hend
      rw [← horig] at hend
      cases ht : tm i <;> simp [ht] at hend


def bit (n : ℕ) : ℤ := if tm n then 1 else 0

theorem bit_bounds (n : ℕ) : 0 ≤ bit n ∧ bit n ≤ 1 := by
  simp only [bit]
  split <;> omega

theorem bit_inj {i j : ℕ} (h : bit i = bit j) : tm i = tm j := by
  unfold bit at h
  cases hi : tm i <;> cases hj : tm j <;> simp [hi,hj] at h ⊢

def ternary (n : ℕ) : Fin 3 :=
  ⟨(bit (n+1)-bit n+1).toNat, by
    have := bit_bounds n
    have := bit_bounds (n+1)
    omega⟩

theorem ternary_diff {i j : ℕ} (h : ternary i = ternary j) :
    bit (i+1)-bit i = bit (j+1)-bit j := by
  have hv := congrArg Fin.val h
  change (bit (i+1)-bit i+1).toNat = (bit (j+1)-bit j+1).toNat at hv
  have := bit_bounds i
  have := bit_bounds (i+1)
  have := bit_bounds j
  have := bit_bounds (j+1)
  omega

theorem ternary_square_free (p : ℕ) (hp : 0 < p) (i : ℕ) :
    ¬ ∀ j : ℕ, j < p → ternary (i+j) = ternary (i+p+j) := by
  intro he
  have hconst : ∀ j : ℕ, j ≤ p →
      bit (i+j) - bit (i+p+j) = bit i - bit (i+p) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hd := ternary_diff (he j (by omega))
      have hprev := ih (by omega)
      rw [show i+(j+1)=i+j+1 by omega, show i+p+(j+1)=i+p+j+1 by omega]
      omega
  have hmid := hconst p le_rfl
  have hb := bit_bounds i
  have hb2 := bit_bounds (i+p)
  have hb3 := bit_bounds (i+p+p)
  have hi : bit i = bit (i+p) := by omega
  apply tm_no_overlap p hp i
  intro j hj
  apply bit_inj
  have h := hconst j hj
  omega

end CartesianSquareFree
