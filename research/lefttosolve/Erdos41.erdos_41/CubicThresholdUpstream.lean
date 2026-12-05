module

prelude
public import StructuralUpstream
public import DecidablePrefixes
public import CofinalCubicViolation

@[expose] public section
namespace Erdos41.CubicThresholdUpstream
open Set PrefixSearch FiniteUnitCubicHorizon MovingCubicPriceShell

/-- The D=1 member of the original finite-deadline reduction, including
the upstream zero-based (i+1)^3 convention and arbitrary stricter caps. -/
theorem empty (cap : ℕ → ℕ) (n : ℕ) (long : K 0≤n)
    (bounded : ∀i<n,cap i≤(i+1)^3) : ¬Nonempty (Prefix cap n) := by
  rintro ⟨row⟩
  let f (i : ℕ) := if h : i-1<n then (row.val ⟨i-1,h⟩).val else 0
  have fits (i : ℕ) (lo : K J<i) (hi : i≤K 0) : i-1<n := by omega
  have site (i : ℕ) (lo : K J<i) (hi : i≤K 0) : f i∈Set.range (fun k : Fin n => (row.val k).val) := by
    exact ⟨⟨i-1,fits i lo hi⟩,by simp [f,fits i lo hi]⟩
  let R := fun x : ℕ => x∈Set.range (fun k : Fin n => (row.val k).val)
  have full : ListTripleBridge.Unique R := (list_B3_iff_upstream R).2 row.property.2
  have localB : ListTripleBridge.Unique (fun x => ∃i,K J<i ∧ i≤K 0 ∧ f i=x) := by
    intro xs ys hxs hys a b eq
    apply full xs ys _ _ a b eq
    · intro x hx
      obtain ⟨i,lo,hi,rfl⟩ := hxs x hx
      exact site i lo hi
    · intro x hx
      obtain ⟨i,lo,hi,rfl⟩ := hys x hx
      exact site i lo hi
  have localI (i j : ℕ) (il : K J<i) (ih : i≤K 0) (jl : K J<j) (jh : j≤K 0)
      (eq : f i=f j) : i=j := by
    let u : Fin n := ⟨i-1,fits i il ih⟩
    let v : Fin n := ⟨j-1,fits j jl jh⟩
    have same : (row.val u).val=(row.val v).val := by simpa [f,u,v,fits i il ih,fits j jl jh] using eq
    have k := congrArg Fin.val (row.property.1.injective same)
    change i-1=j-1 at k
    omega
  obtain ⟨i,lo,hi,bad⟩ := FiniteUnitCubicHorizon.violation f localI localB
  have hi' := fits i lo hi
  have fact := (row.val ⟨i-1,hi'⟩).isLt
  have deadline := bounded (i-1) hi'
  have idx : i-1+1=i := by omega
  rw [idx] at deadline
  simp only [f,dif_pos hi'] at bad
  omega

theorem unit_test_false : prefixExists (fun i => (i+1)^3) (65^8192)=false := by
  have no := empty (fun i => (i+1)^3) (65^8192) (by rw [endpoints.2]) (fun _ _ => Nat.le_refl _)
  cases h : prefixExists (fun i => (i+1)^3) (65^8192) with
  | false => rfl
  | true => exact False.elim (no ((prefixExists_spec _ _).1 h))

/-- Cubic violations at arbitrarily late zero-based positions for exactly
the NtupleCondition of the original problem. -/
theorem price (f : ℕ → ℕ) (inc : StrictMono f) (B3 : NtupleCondition (Set.range f) 3) (n : ℕ) :
    ∃j,n<j ∧ 1089*(j+1)^3<1000*f j := by
  let t := n+2
  have tp : 0<t := by unfold t; omega
  have lower : n+1<rankScale t*K J := by
    have s : t≤rankScale t := by
      have h := Nat.mul_le_mul_right t (by decide : 1≤q)
      simpa only [Nat.one_mul,rankScale] using h
    have positive : 0<K J := by rw [endpoints.1]; exact Nat.pow_pos (by decide)
    have h := Nat.mul_le_mul_left (rankScale t) (Nat.succ_le_of_lt positive)
    simp only [Nat.mul_one] at h
    omega
  let a (i : ℕ) := f (i-1)
  let P := fun x : ℕ => ∃i,f i=x
  have full : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 B3
  have localB : ListTripleBridge.Unique (fun x => ∃i,rankScale t*K J<i ∧ i≤rankScale t*K 0 ∧ a i=x) := by
    intro xs ys hxs hys nl nr eq
    apply full xs ys _ _ nl nr eq
    · intro x hx
      obtain ⟨i,_,_,e⟩ := hxs x hx
      exact ⟨i-1,e⟩
    · intro x hx
      obtain ⟨i,_,_,e⟩ := hys x hx
      exact ⟨i-1,e⟩
  have localI (i j : ℕ) (il : rankScale t*K J<i) (_ : i≤rankScale t*K 0)
      (jl : rankScale t*K J<j) (_ : j≤rankScale t*K 0) (e : a i=a j) : i=j := by
    have k : i-1=j-1 := inc.injective e
    omega
  obtain ⟨i,lo,_,bad⟩ := MovingCubicPriceShell.violation t tp a localI localB
  refine ⟨i-1,by omega,?_⟩
  rw [show i-1+1=i by omega]
  exact bad

/-- Direct strict inequality for the original counting function on [1,N].
It holds arbitrarily far out and includes rows that contain zero. -/
theorem counts (A : Set ℕ) (B3 : NtupleCondition A 3) (infinite : A.Infinite) (n : ℕ) :
    ∃N,n≤N ∧ 1089*(A∩Set.Icc 1 N).ncard^3<1000*N := by
  classical
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have range : Set.range f=A := Nat.range_nth_of_infinite infinite
  have condition : NtupleCondition (Set.range f) 3 := range.symm ▸ B3
  obtain ⟨j,late,violate⟩ := price f inc condition n
  have grows (i : ℕ) : i≤f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have h := inc (Nat.lt_succ_self i); omega
  let N := f j-1
  have pos := grows j
  have cover : A∩Set.Icc 1 N ⊆ Set.range (fun i : Fin j => f i.val) := by
    intro x hx
    have member : x∈Set.range f := range.symm ▸ hx.1
    obtain ⟨i,rfl⟩ := member
    have less : f i<f j := by have := hx.2.2; unfold N at this; omega
    have ij : i<j := inc.lt_iff_lt.mp less
    exact ⟨⟨i,ij⟩,rfl⟩
  have sub := Set.ncard_le_ncard cover (Set.finite_range _)
  have fi : Function.Injective (fun i : Fin j => f i.val) := fun x y eq => Fin.ext (inc.injective eq)
  rw [Set.ncard_range_of_injective fi] at sub
  have card : (A∩Set.Icc 1 N).ncard≤j := by simpa using sub
  have c := Nat.mul_le_mul_left 1089 (Nat.pow_le_pow_left card 3)
  have gap := Nat.pow_lt_pow_left (Nat.lt_succ_self j) (by decide : (3:ℕ)≠0)
  refine ⟨N,by unfold N; omega,?_⟩
  unfold N at *
  omega

end Erdos41.CubicThresholdUpstream
#print axioms Erdos41.CubicThresholdUpstream.empty
#print axioms Erdos41.CubicThresholdUpstream.unit_test_false
#print axioms Erdos41.CubicThresholdUpstream.price
#print axioms Erdos41.CubicThresholdUpstream.counts
