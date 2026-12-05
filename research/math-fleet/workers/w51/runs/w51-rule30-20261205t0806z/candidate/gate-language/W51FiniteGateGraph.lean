import Init

/-!
Equal-length closed walks in a finite labelled graph that carries an
aperiodic trace. Their projected bits at one common offset distinguish
the two walks. Concatenation gives independent choices on each block.
-/
namespace W51.FiniteGateGraph

structure Walk (edge : Nat → Nat → Prop) (a b len : Nat) where
  vertex : Nat → Nat
  first : vertex 0 = a
  last : vertex len = b
  step : ∀ i, i < len → edge (vertex i) (vertex (i+1))

def append {E : Nat → Nat → Prop} {a b c m n : Nat}
    (u : Walk E a b m) (v : Walk E b c n) : Walk E a c (m+n) where
  vertex i := if i < m then u.vertex i else v.vertex (i-m)
  first := by
    by_cases h : 0 < m
    · simpa only [if_pos h] using u.first
    · have hm : m=0 := by omega
      subst m
      simpa [v.first] using u.last.symm.trans u.first
  last := by rw [if_neg (by omega : ¬ m+n<m),show m+n-m=n by omega,v.last]
  step := by
    intro i hi
    by_cases h : i+1 < m
    · rw [if_pos (by omega : i<m), if_pos h]
      exact u.step i (by omega)
    · by_cases j : i<m
      · rw [if_pos j,if_neg h,show i+1-m=0 by omega,v.first]
        have last : u.vertex (i+1)=b := by
          rw [show i+1=m by omega,u.last]
        simpa only [last] using u.step i j
      · rw [if_neg j,if_neg h,show i+1-m=(i-m)+1 by omega]
        exact v.step _ (by omega)

private theorem recurring (n : Nat) (x : Nat → Nat) (bound : ∀ i, x i<n) :
    ∃ v, ∀ T, ∃ t, T ≤ t ∧ x t=v := by
  induction n generalizing x with
  | zero => have := bound 0; omega
  | succ n ih =>
    by_cases h : ∀ T, ∃ t, T ≤ t ∧ x t=n
    · exact ⟨n,h⟩
    · obtain ⟨T,hT⟩ := Classical.not_forall.mp h
      have small (t : Nat) : x (T+t)<n := by
        have b := bound (T+t)
        have ne : x (T+t)≠n := fun eq => hT ⟨T+t,by omega,eq⟩
        omega
      obtain ⟨v,hv⟩ := ih (fun t => x (T+t)) small
      refine ⟨v,fun A => ?_⟩
      obtain ⟨t,ht,e⟩ := hv A
      exact ⟨T+t,by omega,e⟩

/-- Every finite state representation of an aperiodic Boolean trace admits
two equal-length loops whose labels differ at a common offset. -/
theorem two_loops (n : Nat) (E : Nat → Nat → Prop) (label : Nat → Bool)
    (x : Nat → Nat) (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1)))
    (aperiodic : ∀ T p, 0<p → ∃ t, T≤t ∧ label (x (t+p)) ≠ label (x t)) :
    ∃ v L k, k<L ∧ ∃ u w : Walk E v v L, label (u.vertex k) ≠ label (w.vertex k) := by
  obtain ⟨v,hv⟩ := recurring n x bound
  obtain ⟨t₀,_,h₀⟩ := hv 0
  obtain ⟨t₁,after,h₁⟩ := hv (t₀+1)
  let p := t₁-t₀
  have pos : 0<p := by dsimp [p]; omega
  obtain ⟨t,late,diff⟩ := aperiodic t₀ p pos
  obtain ⟨t₂,finish,h₂⟩ := hv (t+p+1)
  let q := t₂-t₀
  let k := t-t₀+p
  have kp : p≤k := by dsimp [k]; omega
  have kq : k<q := by dsimp [q,k]; omega
  have e₁ : x (t₀+p)=v := by rw [show t₀+p=t₁ by dsimp [p]; omega,h₁]
  have e₂ : x (t₀+q)=v := by rw [show t₀+q=t₂ by dsimp [q]; omega,h₂]
  let u : Walk E v v p := {
    vertex := fun j => x (t₀+j)
    first := by simpa using h₀
    last := e₁
    step := fun j _ => actual (t₀+j) }
  let w : Walk E v v q := {
    vertex := fun j => x (t₀+j)
    first := by simpa using h₀
    last := e₂
    step := fun j _ => actual (t₀+j) }
  let uw := append u w
  let wu := append w u
  have eqLen : q+p=p+q := Nat.add_comm _ _
  let wu' : Walk E v v (p+q) := {
    vertex := wu.vertex
    first := wu.first
    last := by rw [← eqLen]; exact wu.last
    step := fun i hi => wu.step i (by omega) }
  refine ⟨v,p+q,k,by omega,uw,wu',?_⟩
  change label (if k<p then x (t₀+k) else x (t₀+(k-p))) ≠
    label (if k<q then x (t₀+k) else x (t₀+(k-q)))
  rw [if_neg (by omega : ¬ k<p),if_pos kq,
    show t₀+(k-p)=t by dsimp [k]; omega,show t₀+k=t+p by dsimp [k]; omega]
  exact Ne.symm diff

#print axioms two_loops
end W51.FiniteGateGraph
