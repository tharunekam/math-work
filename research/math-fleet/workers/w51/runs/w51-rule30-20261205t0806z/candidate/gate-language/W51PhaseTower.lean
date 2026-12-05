import W51WhitePhase

/-! A single compatible family of arithmetic sections retains aperiodicity
through every prescribed finite refinement of the clock. -/

namespace W51.PhaseTower

open W51.GateLanguage

def stride (radix : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => stride radix n * radix n

private def Live (b : Nat → Bool) (radix : Nat → Nat) (n a : Nat) : Prop :=
  a<stride radix n ∧ ¬ EventuallyPeriodic (sectionAt b (stride radix n) a)

theorem refine_section (b : Nat → Bool) (p : Nat) (hp : 0<p) (aper : ¬ EventuallyPeriodic b) :
    ∃ r, r<p ∧ ¬ EventuallyPeriodic (sectionAt b p r) := by
  apply Classical.byContradiction
  intro none
  apply aper (interleave b p hp ?_)
  exact fun r hr => Classical.byContradiction (fun live => none ⟨r,hr,live⟩)

private theorem child (b : Nat → Bool) (d : Nat → Nat) (n a : Nat) (live : Live b d n a) (pos : 0<d n) :
    ∃ u, Live b d (n+1) u ∧ ∃ j, j<d n ∧ u=a+stride d n*j := by
  let P := stride d n
  obtain ⟨j,hj,good⟩ := refine_section (sectionAt b P a) (d n) pos live.2
  have bound : a<P := live.1
  have lim := Nat.mul_le_mul_left P (show j+1≤d n by omega)
  rw [Nat.mul_succ] at lim
  have same : sectionAt (sectionAt b P a) (d n) j=sectionAt b (P*d n) (a+P*j) := by
    funext k
    simp only [sectionAt,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  refine ⟨a+P*j,⟨?_,?_⟩,j,hj,rfl⟩
  · change a+P*j<P*d n
    omega
  · change ¬ EventuallyPeriodic (sectionAt b (P*d n) (a+P*j))
    rwa [←same]

private noncomputable def select (b : Nat → Bool) (d : Nat → Nat) (n a : Nat) : Nat := by
  classical
  exact if h : Live b d n a ∧ 0<d n then Classical.choose (child b d n a h.1 h.2) else 0

private theorem selected (b : Nat → Bool) (d : Nat → Nat) (n a : Nat) (h : Live b d n a) (pos : 0<d n) :
    Live b d (n+1) (select b d n a) ∧ ∃ j, j<d n ∧ select b d n a=a+stride d n*j := by
  classical
  unfold select
  rw [dif_pos ⟨h,pos⟩]
  exact Classical.choose_spec (child b d n a h pos)

private noncomputable def anchor (b : Nat → Bool) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => select b d n (anchor b d n)

private theorem live_anchor (b : Nat → Bool) (d : Nat → Nat) (pos : ∀ i, 0<d i)
    (aper : ¬ EventuallyPeriodic b) (n : Nat) : Live b d n (anchor b d n) := by
  induction n with
  | zero =>
    refine ⟨by decide,?_⟩
    simpa only [anchor,stride,sectionAt,Nat.one_mul,Nat.zero_add] using aper
  | succ n ih => exact (selected b d n (anchor b d n) ih (pos n)).1

private theorem strides (d : Nat → Nat) (n j : Nat) : ∃ k, stride d (n+j)=stride d n*k := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨k,e⟩ := ih
    refine ⟨k*d (n+j),?_⟩
    change stride d (n+j)*d (n+j)=stride d n*(k*d (n+j))
    rw [e,Nat.mul_assoc]

private theorem offsets (a : Nat → Nat) (d : Nat → Nat)
    (links : ∀ n, ∃ j, j<d n ∧ a (n+1)=a n+stride d n*j) (n j : Nat) :
    ∃ k, a (n+j)=a n+stride d n*k := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨k,prior⟩ := ih
    obtain ⟨s,factor⟩ := strides d n j
    obtain ⟨v,_,step⟩ := links (n+j)
    refine ⟨k+s*v,?_⟩
    change a ((n+j)+1)=a n+stride d n*(k+s*v)
    rw [step,prior,factor,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- A coherent infinite arithmetic refinement with no eventually periodic
section at any depth. The same anchors serve every depth simultaneously. -/
theorem coherent (b : Nat → Bool) (aper : ¬ EventuallyPeriodic b) (d : Nat → Nat) (pos : ∀ i, 0<d i) :
    ∃ a : Nat → Nat, a 0=0 ∧
      (∀ n, a n<stride d n ∧ ¬ EventuallyPeriodic (sectionAt b (stride d n) (a n))) ∧
      (∀ n, ∃ j, j<d n ∧ a (n+1)=a n+stride d n*j) ∧
      ∀ n j, ∃ k, a (n+j)=a n+stride d n*k := by
  let a := anchor b d
  have live (n : Nat) : Live b d n (a n) := live_anchor b d pos aper n
  have links (n : Nat) : ∃ j, j<d n ∧ a (n+1)=a n+stride d n*j :=
    (selected b d n (a n) (live n) (pos n)).2
  exact ⟨a,rfl,live,links,offsets a d links⟩

#print axioms stride
#print axioms refine_section
#print axioms coherent
end W51.PhaseTower
