import Mathlib

/-! Exact integer parametrizations of the two ways to refute the universal
common-divisor premise of the registered Sierpiński residual. -/
namespace Sierpinski.NestedFactors

def First (p : ℕ) : Prop :=
  ∃ s d : ℕ, 0<s ∧ 0<d ∧ d∣s*p+1 ∧ 5*s∣d+1

def Second (p : ℕ) : Prop :=
  ∃ s d : ℕ, 0<s ∧ 0<d ∧ d∣s*p+1 ∧ 5*s∣p+d

def Complement (p : ℕ) : Prop :=
  ∃ F q s v : ℕ, 0<F ∧ 0<q ∧ 0<s ∧ 0<v ∧ q+1=s*F ∧ p+F=5*q*v

def Symmetric (p : ℕ) : Prop :=
  ∃ q s v : ℕ, 0<q ∧ 0<s ∧ 0<v ∧ p*(s+q)+1=5*q*s*v

private theorem coefficient_pos {x y : ℕ} (h : 0<x*y) : 0<y := by
  by_contra! h0
  have yz : y=0 := by omega
  simp [yz] at h

/-- The first alternative is exactly a divisor q of a positive offset p+F,
with a second divisibility F|q+1. -/
theorem first_iff (p : ℕ) : First p ↔ Complement p := by
  constructor
  · rintro ⟨s,d,hs,hd,⟨q,hq⟩,⟨v,hv⟩⟩
    have qpos := coefficient_pos (show 0<d*q by rw [←hq]; omega)
    have vpos := coefficient_pos (show 0<(5*s)*v by rw [←hv]; omega)
    have prod : s*(5*q*v)=s*p+(q+1) := calc
      s*(5*q*v)=((5*s)*v)*q := by ring
      _=(d+1)*q := by rw [hv]
      _=s*p+(q+1) := by nlinarith only [hq]
    have pl : p<5*q*v := by
      by_contra! h
      have := Nat.mul_le_mul_left s h
      omega
    let F := 5*q*v-p
    have fp : 0<F := by dsimp [F]; omega
    have eq : p+F=5*q*v := by dsimp [F]; omega
    have sm := congrArg (fun z : ℕ => s*z) eq
    dsimp only at sm
    exact ⟨F,q,s,v,fp,qpos,hs,vpos,by nlinarith only [prod,sm],eq⟩
  · rintro ⟨F,q,s,v,_hF,_hq,hs,hv,hF,hp⟩
    have bound : 5≤5*s*v := by
      have m := Nat.mul_le_mul (show 1≤s from hs) (show 1≤v from hv)
      nlinarith only [m]
    let d := 5*s*v-1
    have pos : 0<d := by dsimp [d]; omega
    have eq : d+1=5*s*v := by dsimp [d]; omega
    have sm := congrArg (fun n : ℕ => s*n) hp
    have qm := congrArg (fun n : ℕ => n*q) eq
    dsimp only at sm qm
    exact ⟨s,d,hs,pos,⟨q,by nlinarith only [sm,qm,hF]⟩,⟨v,eq⟩⟩

/-- For the weighted alternative both positive factors occur symmetrically. -/
theorem second_iff (p : ℕ) : Second p ↔ Symmetric p := by
  constructor
  · rintro ⟨s,d,hs,hd,⟨q,hq⟩,⟨v,hv⟩⟩
    have qpos := coefficient_pos (show 0<d*q by rw [←hq]; omega)
    have vpos := coefficient_pos (show 0<(5*s)*v by rw [←hv]; omega)
    have m := congrArg (fun z : ℕ => q*z) hv
    dsimp only at m
    exact ⟨q,s,v,qpos,hs,vpos,by nlinarith only [m,hq]⟩
  · rintro ⟨q,s,v,_hq,hs,_hv,h⟩
    have more : p<5*s*v := by
      by_contra! le
      have m := Nat.mul_le_mul_left q le
      nlinarith only [m,h,Nat.zero_le (p*s)]
    let d := 5*s*v-p
    have eq : p+d=5*s*v := by dsimp [d]; omega
    have dpos : 0<d := by dsimp [d]; omega
    have m := congrArg (fun z : ℕ => q*z) eq
    dsimp only at m
    exact ⟨s,d,hs,dpos,⟨q,by nlinarith only [h,m]⟩,⟨v,eq⟩⟩

/-- A positive two-factor identity gives a violation for every suitable
denominator; a primality assumption on the shifted factor is unnecessary. -/
theorem shifted_factor {p F q : ℕ} (Fpos : 0<F) (qpos : 0<q)
    (factor : F∣q+1) (shift : 5*q∣p+F) : First p := by
  obtain ⟨s,hs⟩ := factor
  obtain ⟨v,hv⟩ := shift
  exact (first_iff p).mpr ⟨F,q,s,v,Fpos,qpos,
    coefficient_pos (show 0<F*s by rw [←hs]; omega),
    coefficient_pos (show 0<(5*q)*v by rw [←hv]; omega),
    hs.trans (Nat.mul_comm _ _),hv⟩

/-- If p≡1 mod 5, the offset in every first-branch representation is 4 mod 5. -/
theorem offset_class {p F q v : ℕ} (base : p%5=1) (eq : p+F=5*q*v) : F%5=4 := by
  have rearr : 5*q*v=5*(q*v) := by ring
  omega

/-- The symmetric second branch yields a difference-of-squares factorization. -/
theorem quadratic_identity {p q s v : ℕ} (eq : p*(s+q)+1=5*q*s*v) :
    (5*(v:ℤ)*s-p)*(5*(v:ℤ)*q-p)=(p:ℤ)^2+5*v := by
  have hz : (p:ℤ)*(s+q)+1=5*(q:ℤ)*s*v := by exact_mod_cast eq
  linear_combination -(5*(v:ℤ))*hz

/-- Exact original universal premise in terms of the two finite-witness relations. -/
theorem registered_iff (p : ℕ) :
    (∀ s d : ℕ, 0<s → 0<d → d∣s*p+1 → ¬(5*s∣d+1 ∨ 5*s∣p+d)) ↔
      ¬Complement p ∧ ¬Symmetric p := by
  rw [←first_iff,←second_iff]
  constructor
  · intro h
    exact ⟨fun ⟨s,d,hs,hd,div,add⟩ => h s d hs hd div (.inl add),
      fun ⟨s,d,hs,hd,div,add⟩ => h s d hs hd div (.inr add)⟩
  · rintro ⟨left,right⟩ s d hs hd h (a | a)
    · exact left ⟨s,d,hs,hd,h,a⟩
    · exact right ⟨s,d,hs,hd,h,a⟩


/-- Every first-branch representation has a small explicit witness on the
registered residue class. The complement F is at least four. -/
theorem first_bounded {p : ℕ} (base : p%5=1) (hit : First p) :
    ∃ s d : ℕ, 0<s ∧ 0<d ∧ 5*s≤2*p+1 ∧ d≤p+1 ∧
      3*d≤p+1 ∧ d∣s*p+1 ∧ 5*s∣d+1 := by
  obtain ⟨F,q,s,v,_hF,_hq,hs,hv,hF,hP⟩ := (first_iff p).mp hit
  have fc := offset_class base hP
  have four : 4≤F := by omega
  have five : 5≤5*s*v := by
    have h := Nat.mul_le_mul (show 1≤s from hs) (show 1≤v from hv)
    nlinarith only [h]
  let d := 5*s*v-1
  have dpos : 0<d := by dsimp [d]; omega
  have dplus : d+1=5*s*v := by dsimp [d]; omega
  have timesF := congrArg (fun z : ℕ => z*F) dplus
  have timesS := congrArg (fun z : ℕ => s*z) hP
  have timesV := congrArg (fun z : ℕ => 5*v*z) hF
  have timesQ := congrArg (fun z : ℕ => q*z) dplus
  dsimp only at timesF timesS timesV timesQ
  have relation : p+5*v=F*d := by nlinarith only [hP,timesF,timesV]
  have more : 5*v≤d+1 := by
    have h := Nat.mul_le_mul_right (5*v) (show 1≤s from hs)
    nlinarith only [h,dplus]
  have lower := Nat.mul_le_mul_right d four
  have bd : 3*d≤p+1 := by nlinarith only [lower,relation,more]
  have sb : 5*s≤d+1 := by
    have h := Nat.mul_le_mul_left (5*s) (show 1≤v from hv)
    nlinarith only [h,dplus]
  exact ⟨s,d,hs,dpos,by omega,by omega,bd,
    ⟨q,by nlinarith only [timesS,timesQ,hF]⟩,⟨v,dplus⟩⟩

private theorem ordered_second {p q s v : ℕ} (hs : 0<s) (hv : 0<v)
    (order : s≤q) (eq : p*(s+q)+1=5*q*s*v) :
    ∃ s d : ℕ, 0<s ∧ 0<d ∧ 5*s≤2*p+1 ∧ d≤p+1 ∧ d∣s*p+1 ∧ 5*s∣p+d := by
  have qpos : 0<q := by omega
  have more : p<5*s*v := by
    by_contra! le
    have m := Nat.mul_le_mul_left q le
    nlinarith only [m,eq,Nat.zero_le (p*s)]
  have slim : 5*s*v≤2*p+1 := by
    by_contra! h
    have low : q*(2*p+1) < q*(5*s*v) := Nat.mul_lt_mul_of_pos_left h qpos
    have ord := Nat.mul_le_mul_left p order
    nlinarith only [low,ord,eq,qpos]
  let d := 5*s*v-p
  have dpos : 0<d := by dsimp [d]; omega
  have pd : p+d=5*s*v := by dsimp [d]; omega
  have qm := congrArg (fun z : ℕ => q*z) pd
  dsimp only at qm
  have sp := Nat.mul_le_mul_left (5*s) (show 1≤v from hv)
  refine ⟨s,d,hs,dpos,?_,by omega,⟨q,by nlinarith only [qm,eq]⟩,⟨v,pd⟩⟩
  nlinarith only [slim,sp]

/-- Interchanging the two coordinates of a symmetric witness bounds the
weighted divisor by p+1 as well. -/
theorem second_bounded {p : ℕ} (hit : Second p) :
    ∃ s d : ℕ, 0<s ∧ 0<d ∧ 5*s≤2*p+1 ∧ d≤p+1 ∧ d∣s*p+1 ∧ 5*s∣p+d := by
  obtain ⟨q,s,v,hq,hs,hv,eq⟩ := (second_iff p).mp hit
  rcases le_total s q with order | order
  · exact ordered_second hs hv order eq
  · apply ordered_second hq hv order
    calc
      p*(q+s)+1=p*(s+q)+1 := by ring
      _=5*q*s*v := eq
      _=5*s*q*v := by ring

/-- The two quantifiers in the registered nested test need only be checked
in the explicit linear window. -/
theorem linear_window_iff {p : ℕ} (base : p%5=1) :
    (∀ s d : ℕ, 0<s → 0<d → d∣s*p+1 → ¬(5*s∣d+1 ∨ 5*s∣p+d)) ↔
    (∀ s d : ℕ, 0<s → 0<d → 5*s≤2*p+1 → d≤p+1 → d∣s*p+1 →
      ¬(5*s∣d+1 ∨ 5*s∣p+d)) := by
  constructor
  · exact fun full s d hs hd _ _ div => full s d hs hd div
  · intro window s d hs hd div fail
    rcases fail with lo | wt
    · obtain ⟨s',d',hs',hd',sb,db,_third,div',violation⟩ :=
        first_bounded base (show First p from ⟨s,d,hs,hd,div,lo⟩)
      exact window s' d' hs' hd' sb db div' (.inl violation)
    · obtain ⟨s',d',hs',hd',sb,db,div',violation⟩ :=
        second_bounded (show Second p from ⟨s,d,hs,hd,div,wt⟩)
      exact window s' d' hs' hd' sb db div' (.inr violation)

end Sierpinski.NestedFactors
