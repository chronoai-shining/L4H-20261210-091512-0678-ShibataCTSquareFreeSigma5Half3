import FourModel

open private ShibataQuaternaryCartesian.shapeWithFuel from FourModel
open private ShibataQuaternaryCartesian.leftmostMinimum from FourModel

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

abbrev atIdx (w : List (Fin 4)) (i : ℕ) : Fin 4 := w.getD i 0

def IsMinAt (w : List (Fin 4)) (lo hi k : ℕ) : Prop :=
  lo ≤ k ∧ k ≤ hi ∧ ∀ j, lo ≤ j → j ≤ hi →
    atIdx w k ≤ atIdx w j ∧ (j < k → atIdx w k < atIdx w j)

theorem leftmostMinimum_spec (a : Fin 4) (w : List (Fin 4)) :
    let m := ShibataQuaternaryCartesian.leftmostMinimum a w
    m.2 < (a::w).length ∧ m.1 = atIdx (a::w) m.2 ∧
      IsMinAt (a::w) 0 w.length m.2 := by
  induction w generalizing a with
  | nil => simp [ShibataQuaternaryCartesian.leftmostMinimum, IsMinAt, atIdx]
  | cons b w ih =>
    let m := ShibataQuaternaryCartesian.leftmostMinimum b w
    have h := ih b
    change m.2 < (b::w).length ∧ m.1 = atIdx (b::w) m.2 ∧
      IsMinAt (b::w) 0 w.length m.2 at h
    obtain ⟨hm, hv, hmin⟩ := h
    have he : ShibataQuaternaryCartesian.leftmostMinimum a (b::w) = if a ≤ m.1 then (a,0) else (m.1,m.2+1) := by
      rw [ShibataQuaternaryCartesian.leftmostMinimum]
    rw [he]
    split
    · rename_i hle
      refine ⟨by simp, by simp [atIdx], ?_⟩
      refine ⟨by omega, by simp, ?_⟩
      intro j _ hj
      cases j with
      | zero => simp
      | succ j =>
        have hbound : j ≤ w.length := by simpa using hj
        obtain ⟨hjle,-⟩ := hmin.2.2 j (by omega) hbound
        refine ⟨?_, by omega⟩
        simp only [atIdx, List.getD_cons_zero, List.getD_cons_succ] at *
        exact hle.trans (hv ▸ hjle)
    · rename_i hle
      refine ⟨by simp at hm ⊢; omega, by simpa [atIdx] using hv, ?_⟩
      refine ⟨by omega, by simp at hm ⊢; omega, ?_⟩
      intro j _ hj
      cases j with
      | zero =>
        have hlt : m.1 < a := lt_of_not_ge hle
        simp only [atIdx, List.getD_cons_zero, List.getD_cons_succ]
        change atIdx (b::w) m.2 ≤ a ∧ (0 < m.2+1 → atIdx (b::w) m.2 < a)
        rw [← hv]
        exact ⟨hlt.le,fun _ => hlt⟩
      | succ j =>
        have hbound : j ≤ w.length := by simpa using hj
        obtain ⟨hjle,hjlt⟩ := hmin.2.2 j (by omega) hbound
        simp only [atIdx, List.getD_cons_succ]
        exact ⟨hjle,fun h => hjlt (by omega)⟩

def nodeCount : Shape → ℕ
  | .empty => 0
  | .node l r => nodeCount l + nodeCount r + 1

theorem nodeCount_shapeWithFuel (fuel : ℕ) (w : List (Fin 4)) (h : w.length ≤ fuel) :
    nodeCount (ShibataQuaternaryCartesian.shapeWithFuel fuel w) = w.length := by
  induction fuel generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rfl
  | succ fuel ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      let k := (ShibataQuaternaryCartesian.leftmostMinimum a w).2
      have hk : k < (a::w).length := (leftmostMinimum_spec a w).1
      have htake : ((a::w).take k).length = k := by rw [List.length_take, min_eq_left (by omega)]
      have hdrop : ((a::w).drop (k+1)).length = (a::w).length-(k+1) := List.length_drop
      change nodeCount (Shape.node (ShibataQuaternaryCartesian.shapeWithFuel fuel ((a::w).take k))
        (ShibataQuaternaryCartesian.shapeWithFuel fuel ((a::w).drop (k+1)))) = _
      rw [nodeCount, ih _ (by omega), ih _ (by omega), htake, hdrop]
      omega

theorem take_atIdx {w : List (Fin 4)} {i k : ℕ} (hi : i < k) :
    atIdx (w.take k) i = atIdx w i := by
  simp [atIdx, List.getD_eq_getElem?_getD, hi]

theorem drop_atIdx (w : List (Fin 4)) (k i : ℕ) :
    atIdx (w.drop k) i = atIdx w (k+i) := by
  simp [atIdx,List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem minAt_unique {w : List (Fin 4)} {lo hi i j : ℕ}
    (hi' : IsMinAt w lo hi i) (hj' : IsMinAt w lo hi j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have h1 := (hi'.2.2 j hj'.1 hj'.2.1).1
    have h2 := (hj'.2.2 i hi'.1 hi'.2.1).2 h
    exact False.elim (not_lt_of_ge h1 h2)
  · exact h
  · have h1 := (hj'.2.2 i hi'.1 hi'.2.1).1
    have h2 := (hi'.2.2 j hj'.1 hj'.2.1).2 h
    exact False.elim (not_lt_of_ge h1 h2)


theorem minAt_take_iff {w : List (Fin 4)} {d lo hi k : ℕ} (h : hi < d) :
    IsMinAt (w.take d) lo hi k ↔ IsMinAt w lo hi k := by
  constructor <;> intro hm
  · refine ⟨hm.1,hm.2.1,?_⟩
    intro j hj hj'
    have hmin := hm.2.2 j hj hj'
    rw [take_atIdx (by have := hm.2.1; omega : k < d), take_atIdx (by omega : j < d)] at hmin
    exact hmin
  · refine ⟨hm.1,hm.2.1,?_⟩
    intro j hj hj'
    rw [take_atIdx (by have := hm.2.1; omega : k < d), take_atIdx (by omega : j < d)]
    exact hm.2.2 j hj hj'

theorem minAt_drop_iff {w : List (Fin 4)} {d lo hi k : ℕ} (hlo : d ≤ lo) (hdk : d ≤ k) (hhigh : lo ≤ hi) :
    IsMinAt (w.drop d) (lo-d) (hi-d) (k-d) ↔ IsMinAt w lo hi k := by
  by_cases hk : lo ≤ k
  · constructor
    · intro hm
      refine ⟨hk, by have hki := hm.2.1; omega, ?_⟩
      intro j hj hj'
      have hjd : d ≤ j := by omega
      have hd := hm.2.2 (j-d) (by omega) (by omega)
      rw [drop_atIdx, drop_atIdx, show d+(k-d)=k by omega, show d+(j-d)=j by omega] at hd
      exact ⟨hd.1,fun h => hd.2 (by omega)⟩
    · intro hm
      refine ⟨by omega,by have := hm.2.1; omega,?_⟩
      intro j hj hj'
      rw [drop_atIdx,drop_atIdx,show d+(k-d)=k by omega]
      have hmin := hm.2.2 (d+j) (by omega) (by have := hm.2.1; omega)
      exact ⟨hmin.1,fun h => hmin.2 (by omega)⟩
  · have hk' : ¬ IsMinAt w lo hi k := fun hm => hk hm.1
    -- The subtraction can erase a failed lower bound when lo equals d.
    -- The instance used below always has d ≤ k.
    have hd' : ¬ IsMinAt (w.drop d) (lo-d) (hi-d) (k-d) := by
      intro hm
      have := hm.1
      omega
    simp [hk', hd']


theorem minAt_subinterval {w : List (Fin 4)} {l r a b k : ℕ}
    (hm : IsMinAt w l r k) (ha : l ≤ a) (hb : b ≤ r)
    (hak : a ≤ k) (hkb : k ≤ b) :
    IsMinAt w a b k :=
  ⟨hak,hkb,fun j hj hj' => hm.2.2 j (by omega) (by omega)⟩

theorem sameShape_minAt (fuel : ℕ) (a b : List (Fin 4))
    (ha : a.length ≤ fuel) (hb : b.length ≤ fuel)
    (he : ShibataQuaternaryCartesian.shapeWithFuel fuel a =
      ShibataQuaternaryCartesian.shapeWithFuel fuel b)
    (lo hi k : ℕ) (hh : hi < a.length) (hm : IsMinAt a lo hi k) :
    IsMinAt b lo hi k := by
  induction fuel generalizing a b lo hi k with
  | zero => omega
  | succ fuel ih =>
    have hlen : a.length = b.length := by
      rw [← nodeCount_shapeWithFuel _ _ ha, ← nodeCount_shapeWithFuel _ _ hb, he]
    cases a with
    | nil => simp at hh
    | cons x a =>
      cases b with
      | nil => simp at hlen
      | cons y b =>
        let ka := (ShibataQuaternaryCartesian.leftmostMinimum x a).2
        let kb := (ShibataQuaternaryCartesian.leftmostMinimum y b).2
        have hka : ka < (x::a).length := (leftmostMinimum_spec x a).1
        have hkb : kb < (y::b).length := (leftmostMinimum_spec y b).1
        have hat : ((x::a).take ka).length = ka := by rw [List.length_take, min_eq_left (by omega)]
        have hbt : ((y::b).take kb).length = kb := by rw [List.length_take, min_eq_left (by omega)]
        have had : ((x::a).drop (ka+1)).length = (x::a).length-(ka+1) := List.length_drop
        have hbd : ((y::b).drop (kb+1)).length = (y::b).length-(kb+1) := List.length_drop
        change Shape.node (ShibataQuaternaryCartesian.shapeWithFuel fuel ((x::a).take ka))
            (ShibataQuaternaryCartesian.shapeWithFuel fuel ((x::a).drop (ka+1))) =
          Shape.node (ShibataQuaternaryCartesian.shapeWithFuel fuel ((y::b).take kb))
            (ShibataQuaternaryCartesian.shapeWithFuel fuel ((y::b).drop (kb+1))) at he
        injection he with hl hr
        have hk : ka = kb := by
          rw [← hat, ← hbt, ← nodeCount_shapeWithFuel fuel _ (by omega),
            ← nodeCount_shapeWithFuel fuel _ (by omega), hl]
        have hlo : lo ≤ k := hm.1
        have hki : k ≤ hi := hm.2.1
        by_cases hleft : hi < ka
        · apply minAt_take_iff (d := kb) (by omega : hi < kb) |>.mp
          apply ih _ _ (by omega) (by omega) hl
            lo hi k (by omega)
          exact (minAt_take_iff hleft).mpr hm
        · by_cases hright : ka < lo
          · apply minAt_drop_iff (d := kb+1) (by omega : kb+1 ≤ lo)
              (by omega : kb+1 ≤ k) (by omega : lo ≤ hi) |>.mp
            have hmt := (minAt_drop_iff (d := ka+1) (by omega : ka+1 ≤ lo)
              (by omega : ka+1 ≤ k) (by omega : lo ≤ hi)).mpr hm
            have hr' := ih _ _ (by omega) (by omega) hr (lo-(ka+1)) (hi-(ka+1))
              (k-(ka+1)) (by omega) hmt
            simpa [hk] using hr'
          · have hminA : IsMinAt (x::a) 0 a.length ka := (leftmostMinimum_spec x a).2.2
            have hminB : IsMinAt (y::b) 0 b.length kb := (leftmostMinimum_spec y b).2.2
            have hsubA := minAt_subinterval hminA (show 0 ≤ lo from Nat.zero_le _)
              (show hi ≤ a.length by simpa using hh) (show lo ≤ ka by omega) (show ka ≤ hi by omega)
            have hsubB := minAt_subinterval hminB (show 0 ≤ lo from Nat.zero_le _)
              (show hi ≤ b.length by simp at hlen hh; omega) (show lo ≤ kb by omega) (show kb ≤ hi by omega)
            have hk' := minAt_unique hm hsubA
            simpa [hk',hk] using hsubB

theorem shape_minAt {a b : List (Fin 4)} (hlen : a.length = b.length)
    (he : shape a = shape b) (lo hi k : ℕ) (hh : hi < a.length)
    (hm : IsMinAt a lo hi k) : IsMinAt b lo hi k := by
  unfold shape at he
  rw [← hlen] at he
  exact sameShape_minAt a.length a b le_rfl (by omega) he lo hi k hh hm

end CartesianSquareFree
