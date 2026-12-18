import MorphismData

namespace CartesianSquareFree

open ShibataQuaternaryCartesian

def MinOn (w : ℕ → Fin 4) (lo hi k : ℕ) : Prop :=
  lo ≤ k ∧ k ≤ hi ∧ ∀ j, lo ≤ j → j ≤ hi →
    w k ≤ w j ∧ (j < k → w k < w j)

theorem minOn_unique {w : ℕ → Fin 4} {lo hi i j : ℕ}
    (hi' : MinOn w lo hi i) (hj' : MinOn w lo hi j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge (hi'.2.2 j hj'.1 hj'.2.1).1
      ((hj'.2.2 i hi'.1 hi'.2.1).2 h))
  · exact h
  · exact False.elim (not_lt_of_ge (hj'.2.2 i hi'.1 hi'.2.1).1
      ((hi'.2.2 j hj'.1 hj'.2.1).2 h))

theorem minAt_factor_iff (w : ℕ → Fin 4) (i h lo hi k : ℕ) (hh : hi<h) :
    IsMinAt (factor w i h) lo hi k ↔ MinOn w (i+lo) (i+hi) (i+k) := by
  constructor
  · intro hm
    refine ⟨by have := hm.1; omega,by have := hm.2.1; omega,?_⟩
    intro j hj hj'
    have he := hm.2.2 (j-i) (by omega) (by omega)
    rw [factor_atIdx _ _ _ _ (by have := hm.2.1; omega),
        factor_atIdx _ _ _ _ (by omega),show i+(j-i)=j by omega] at he
    exact ⟨he.1,fun hjk => he.2 (by omega)⟩
  · intro hm
    refine ⟨by have := hm.1; omega,by have := hm.2.1; omega,?_⟩
    intro j hj hj'
    rw [factor_atIdx _ _ _ _ (by have := hm.2.1; omega),factor_atIdx _ _ _ _ (by omega)]
    have he := hm.2.2 (i+j) (by omega) (by omega)
    exact ⟨he.1,fun hjk => he.2 (by omega)⟩

theorem transfer_minOn {w : ℕ → Fin 4} {i h : ℕ}
    (he : shape (factor w i h) = shape (factor w (i+h) h))
    {lo hi k : ℕ} (hlo : i ≤ lo) (hhi : hi < i+h)
    (hm : MinOn w lo hi k) : MinOn w (lo+h) (hi+h) (k+h) := by
  have hk := hm.1
  have hk' := hm.2.1
  have ha : IsMinAt (factor w i h) (lo-i) (hi-i) (k-i) := by
    apply (minAt_factor_iff w i h (lo-i) (hi-i) (k-i) (by omega)).mpr
    simpa only [show i+(lo-i)=lo by omega,show i+(hi-i)=hi by omega,
      show i+(k-i)=k by omega] using hm
  have hb := shape_minAt (by simp [factor_length]) he (lo-i) (hi-i) (k-i)
    (by simpa [factor_length] using (show hi-i<h by omega)) ha
  have hc := (minAt_factor_iff w (i+h) h (lo-i) (hi-i) (k-i) (by omega)).mp hb
  simpa only [show i+h+(lo-i)=lo+h by omega,show i+h+(hi-i)=hi+h by omega,
    show i+h+(k-i)=k+h by omega] using hc

theorem minOn_pair {w : ℕ → Fin 4} {j : ℕ} :
    MinOn w j (j+1) j ↔ w j ≤ w (j+1) := by
  constructor
  · intro hm; exact (hm.2.2 (j+1) (by omega) le_rfl).1
  · intro h
    refine ⟨le_rfl,by omega,?_⟩
    intro k hk hk'
    have : k=j ∨ k=j+1 := by omega
    rcases this with rfl | rfl
    · exact ⟨le_rfl,by omega⟩
    · exact ⟨h,by omega⟩

theorem comparison_transfer {w : ℕ → Fin 4} {i h j : ℕ}
    (he : shape (factor w i h) = shape (factor w (i+h) h))
    (hj : i ≤ j) (hj' : j+1 < i+h) :
    (w j ≤ w (j+1)) ↔ (w (j+h) ≤ w (j+h+1)) := by
  have hforward : w j ≤ w (j+1) → w (j+h) ≤ w (j+h+1) := by
    intro hle
    have hh := transfer_minOn he hj hj' (minOn_pair.mpr hle)
    have hh' : MinOn w (j+h) (j+h+1) (j+h) := by
      simpa only [show j+1+h=j+h+1 by omega] using hh
    exact minOn_pair.mp hh'
  refine ⟨hforward,?_⟩
  intro hle
  by_contra hnot
  have ht : w (j+1)<w j := lt_of_not_ge hnot
  have hm : MinOn w j (j+1) (j+1) := by
    refine ⟨by omega,le_rfl,?_⟩
    intro k hk hk'
    have : k=j ∨ k=j+1 := by omega
    rcases this with rfl | rfl
    · exact ⟨ht.le,fun _ => ht⟩
    · exact ⟨le_rfl,by omega⟩
  have hh := transfer_minOn he hj hj' hm
  have hi : MinOn w (j+h) (j+1+h) (j+h) := by
    rw [show j+1+h=j+h+1 by omega]
    exact minOn_pair.mpr hle
  have := minOn_unique hh hi
  omega

def signature : Fin 11 → Bool := ![true,true,true,false,true,false,true,true,false,false,false]

theorem code_cmp :
    ∀ a b : Fin 3, ∀ r : Fin 11,
      (code a r ≤ (if r.val=10 then code b 0 else code a ⟨(r.val+1)%11,by omega⟩)) ↔
        signature r = true := by decide

theorem encoded_cmp (v : ℕ → Fin 3) (n : ℕ) :
    (encoded v n ≤ encoded v (n+1)) ↔
      signature ⟨n%11,by omega⟩ = true := by
  let r : Fin 11 := ⟨n%11,by omega⟩
  have hc := code_cmp (v (n/11)) (v (n/11+1)) r
  by_cases h : n%11=10
  · have hq : (n+1)/11=n/11+1 := by omega
    have hr : (n+1)%11=0 := by omega
    have hr' : (⟨(n+1)%11,by omega⟩ : Fin 11) = 0 := Fin.ext hr
    unfold encoded
    rw [hq,hr']
    simpa only [r,h,ite_true] using hc
  · have hq : (n+1)/11=n/11 := by omega
    have hr : (n+1)%11=(n%11+1)%11 := by omega
    have hr' : (⟨(n+1)%11,by omega⟩ : Fin 11) = ⟨(n%11+1)%11,by omega⟩ := Fin.ext hr
    unfold encoded
    rw [hq,hr']
    simpa only [r,h,ite_false] using hc

theorem signature_period :
    ∀ s r : Fin 11,
      (∀ j : Fin 11, signature ⟨(s.val+j.val)%11,by omega⟩ =
        signature ⟨(s.val+r.val+j.val)%11,by omega⟩) → r.val=0 := by decide

theorem long_period {v : ℕ → Fin 3} {i h : ℕ} (hh : 12≤h)
    (he : shape (factor (encoded v) i h) = shape (factor (encoded v) (i+h) h)) :
    h%11=0 := by
  apply signature_period ⟨i%11,by omega⟩ ⟨h%11,by omega⟩
  intro j
  have hj := j.isLt
  have hc := comparison_transfer he (j:=i+j.val) (by omega) (by omega)
  rw [encoded_cmp,encoded_cmp] at hc
  have hf : (⟨(i+j.val)%11,by omega⟩ : Fin 11) = ⟨(i%11+j.val)%11,by omega⟩ := Fin.ext (by change (i+j.val)%11 = (i%11+j.val)%11; omega)
  have hg : (⟨(i+j.val+h)%11,by omega⟩ : Fin 11) =
      ⟨(i%11+h%11+j.val)%11,by omega⟩ := Fin.ext (by change (i+j.val+h)%11 = (i%11+h%11+j.val)%11; omega)
  rw [hf,hg] at hc
  exact Bool.eq_iff_iff.mpr hc


abbrev CodeMin (s : Fin 3) (lo hi k : Fin 11) : Prop :=
  lo ≤ k ∧ k ≤ hi ∧ ∀ j : Fin 11, lo ≤ j → j ≤ hi →
    code s k ≤ code s j ∧ (j<k → code s k < code s j)

def prefixRootA : Fin 3 → Fin 11 := ![4,1,1]
def prefixRootB : Fin 3 → Fin 11 := ![4,2,4]
def suffixRootA : Fin 3 → Fin 11 := ![7,7,9]
def suffixRootB : Fin 3 → Fin 11 := ![7,10,10]

theorem prefixRootA_spec : ∀ s : Fin 3, CodeMin s 1 4 (prefixRootA s) := by decide
theorem prefixRootB_spec : ∀ s : Fin 3, CodeMin s 2 4 (prefixRootB s) := by decide
theorem suffixRootA_spec : ∀ s : Fin 3, CodeMin s 7 9 (suffixRootA s) := by decide
theorem suffixRootB_spec : ∀ s : Fin 3, CodeMin s 7 10 (suffixRootB s) := by decide

theorem prefixRoots_inj : ∀ a b : Fin 3,
    prefixRootA a = prefixRootA b → prefixRootB a = prefixRootB b → a=b := by decide

theorem suffixRoots_inj : ∀ a b : Fin 3,
    suffixRootA a = suffixRootA b → suffixRootB a = suffixRootB b → a=b := by decide

theorem encoded_block (v : ℕ → Fin 3) (q : ℕ) (j : Fin 11) :
    encoded v (11*q+j.val) = code (v q) j := by
  have hq : (11*q+j.val)/11=q := by have := j.isLt; omega
  have hr : (⟨(11*q+j.val)%11,by omega⟩ : Fin 11) = j := by
    apply Fin.ext
    change (11*q+j.val)%11=j.val
    have := j.isLt
    omega
  unfold encoded
  rw [hq,hr]

theorem codeMin_minOn (v : ℕ → Fin 3) (q : ℕ) (lo hi k : Fin 11)
    (hm : CodeMin (v q) lo hi k) :
    MinOn (encoded v) (11*q+lo.val) (11*q+hi.val) (11*q+k.val) := by
  have h1 : lo.val ≤ k.val := hm.1
  have h2 : k.val ≤ hi.val := hm.2.1
  refine ⟨by omega,by omega,?_⟩
  intro l hl hl'
  let j : Fin 11 := ⟨l-11*q,by have := hi.isLt; omega⟩
  have hj : 11*q+j.val=l := by dsimp [j]; omega
  have hjlo : lo≤j := by change lo.val≤l-11*q; omega
  have hjhi : j≤hi := by change l-11*q≤hi.val; omega
  obtain ⟨h_le,h_lt⟩ := hm.2.2 j hjlo hjhi
  rw [← hj,encoded_block,encoded_block]
  exact ⟨h_le, fun hjk => h_lt (by change j.val<k.val; omega)⟩

theorem blockRootEq {v : ℕ → Fin 3} {i p q : ℕ}
    (he : shape (factor (encoded v) i (11*p)) = shape (factor (encoded v) (i+11*p) (11*p)))
    (lo hi : Fin 11) (root : Fin 3 → Fin 11) (cert : ∀ s,CodeMin s lo hi (root s))
    (hlo : i ≤ 11*q+lo.val) (hhi : 11*q+hi.val < i+11*p) :
    root (v q) = root (v (q+p)) := by
  have ha := codeMin_minOn v q lo hi (root (v q)) (cert _)
  have hb := codeMin_minOn v (q+p) lo hi (root (v (q+p))) (cert _)
  have hshift := transfer_minOn he hlo hhi ha
  have heq : 11*q+ (root (v q)).val +11*p = 11*(q+p)+(root (v (q+p))).val := by
    apply minOn_unique (w:=encoded v) (lo:=11*(q+p)+lo.val) (hi:=11*(q+p)+hi.val)
    · simpa only [show 11*q+lo.val+11*p=11*(q+p)+lo.val by omega,
          show 11*q+hi.val+11*p=11*(q+p)+hi.val by omega] using hshift
    · exact hb
  apply Fin.ext
  omega

theorem encoded_long (v : ℕ → Fin 3)
    (hv : ∀ p : ℕ, 0 < p → ∀ i, ¬ ∀ j : ℕ, j<p → v (i+j)=v (i+p+j))
    (i h : ℕ) (hh : 12≤h) :
    shape (factor (encoded v) i h) ≠ shape (factor (encoded v) (i+h) h) := by
  intro he
  have hm := long_period hh he
  let p := h/11
  have hp : 0<p := by omega
  have hp' : h=11*p := by omega
  rw [hp'] at he
  let q := i/11
  by_cases hr : i%11≤7
  · apply hv p hp q
    intro j hj
    have ha := blockRootEq (q:=q+j) he 7 9 suffixRootA suffixRootA_spec (by
      change i≤11*(q+j)+7; omega) (by change 11*(q+j)+9 < i+11*p; omega)
    have hb := blockRootEq (q:=q+j) he 7 10 suffixRootB suffixRootB_spec (by
      change i≤11*(q+j)+7; omega) (by change 11*(q+j)+10 < i+11*p; omega)
    rw [show q+p+j=q+j+p by omega]
    exact suffixRoots_inj _ _ ha hb
  · apply hv p hp (q+1)
    intro j hj
    have ha := blockRootEq (q:=q+1+j) he 1 4 prefixRootA prefixRootA_spec (by
      change i≤11*(q+1+j)+1; omega) (by change 11*(q+1+j)+4 < i+11*p; omega)
    have hb := blockRootEq (q:=q+1+j) he 2 4 prefixRootB prefixRootB_spec (by
      change i≤11*(q+1+j)+2; omega) (by change 11*(q+1+j)+4 < i+11*p; omega)
    rw [show q+1+p+j=q+1+j+p by omega]
    exact prefixRoots_inj _ _ ha hb

end CartesianSquareFree
