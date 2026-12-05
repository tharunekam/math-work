import W51ShortWalk
import W51GateRealization

namespace W51.FiniteGateGraph

private def pairCode (n a b : Nat) := a+n*b

private theorem low {n a b : Nat} (h : a<n) : pairCode n a b % n=a := by
  rw [pairCode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

private theorem high {n a b : Nat} (h : a<n) : pairCode n a b / n=b := by
  rw [pairCode,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

private theorem pair_range {n a b : Nat} (h : a<n) (j : b<n) : pairCode n a b<n*n := by
  have e := Nat.mul_le_mul_left n (show b+1≤n by omega)
  rw [Nat.mul_succ] at e
  unfold pairCode
  omega

/-- Two equal-length loops with a visible difference have such a witness
with fewer than twice the square of the number of vertices. Compress the
two synchronized paths before and after their differing labels. -/
theorem bounded_loops {E : Nat → Nat → Prop} {label : Nat → Bool} {v L k n : Nat}
    (hk : k<L) (u w : Walk E v v L)
    (hu : ∀ i, i≤L → u.vertex i<n) (hw : ∀ i, i≤L → w.vertex i<n)
    (diff : label (u.vertex k)≠label (w.vertex k)) :
    ∃ M j, M<2*(n*n) ∧ j<M ∧ ∃ f g : Walk E v v M, label (f.vertex j)≠label (g.vertex j) := by
  let P (a b : Nat) := E (a%n) (b%n) ∧ E (a/n) (b/n)
  let pair (t : Nat) := pairCode n (u.vertex t) (w.vertex t)
  have lower (i : Nat) (hi : i≤L) : pair i % n=u.vertex i := low (hu i hi)
  have upper (i : Nat) (hi : i≤L) : pair i / n=w.vertex i := high (hu i hi)
  have bounded (i : Nat) (hi : i≤L) : pair i<n*n := pair_range (hu i hi) (hw i hi)
  have next (i : Nat) (hi : i<L) : P (pair i) (pair (i+1)) := by
    unfold P
    rw [lower i (by omega),lower (i+1) (by omega),upper i (by omega),upper (i+1) (by omega)]
    exact ⟨u.step i hi,w.step i hi⟩
  have piece (t m : Nat) (h : t+m≤L) :
      ∃ d, d<n*n ∧ ∃ z : Walk P (pair t) (pair (t+m)) d, ∀ i, i≤d → z.vertex i<n*n := by
    let long : Walk P (pair t) (pair (t+m)) m := {
      vertex := fun i => pair (t+i)
      first := by simp
      last := rfl
      step := fun i hi => next (t+i) (by omega) }
    exact short_walk long (fun i hi => bounded (t+i) (by omega))
  obtain ⟨d,hd,f,_⟩ := piece 0 k (by omega)
  obtain ⟨e,he,g,_⟩ := piece k (L-k) (by omega)
  have join : pair (0+k)=pair k := by rw [Nat.zero_add]
  have back : pair (k+(L-k))=pair 0 := by
    rw [show k+(L-k)=L by omega]
    simp only [pair,u.last,w.last,u.first,w.first]
  let a : Walk P (pair 0) (pair k) d := {
    vertex := f.vertex, first := f.first, last := f.last.trans join, step := f.step }
  let b : Walk P (pair k) (pair 0) e := {
    vertex := g.vertex, first := g.first, last := g.last.trans back, step := g.step }
  have different : pair k≠pair 0 := by
    intro eq
    have left := lower k (by omega)
    have right := upper k (by omega)
    rw [eq,lower 0 (by omega),u.first] at left
    rw [eq,upper 0 (by omega),w.first] at right
    exact diff (congrArg label (left.symm.trans right))
  have pos : 0<e := by
    by_cases eq : e=0
    · have z := b.last
      have h : b.vertex e=b.vertex 0 := congrArg b.vertex eq
      exact False.elim (different (b.first.symm.trans (h.symm.trans z)))
    · omega
  let c := append a b
  have mid : c.vertex d=pair k := by simp [c,append,b.first]
  let f' : Walk E v v (d+e) := {
    vertex := fun i => c.vertex i % n
    first := by rw [c.first,lower 0 (by omega),u.first]
    last := by rw [c.last,lower 0 (by omega),u.first]
    step := fun i hi => (c.step i hi).1 }
  let g' : Walk E v v (d+e) := {
    vertex := fun i => c.vertex i / n
    first := by rw [c.first,upper 0 (by omega),w.first]
    last := by rw [c.last,upper 0 (by omega),w.first]
    step := fun i hi => (c.step i hi).2 }
  refine ⟨d+e,d,by omega,by omega,f',g',?_⟩
  change label (c.vertex d % n)≠label (c.vertex d / n)
  rwa [mid,lower k (by omega),upper k (by omega)]

#print axioms bounded_loops
end W51.FiniteGateGraph
