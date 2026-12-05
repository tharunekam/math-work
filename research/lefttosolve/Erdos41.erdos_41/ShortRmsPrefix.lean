module

prelude
public import ShortRmsCubicPrice
public import StructuralUpstream
public import DecidablePrefixes

@[expose] public section
namespace Erdos41.ShortRmsPrefix
open Set PrefixSearch

/-- Emptiness for every sufficiently long original-prefix deadline
dominated by the exact rational price 3/2. -/
theorem empty (cap : ℕ → ℕ) (n : ℕ) (long : 2^2991≤n)
    (bounded : ∀i<n,2*cap i≤3*(i+1)^3) : ¬Nonempty (Prefix cap n) := by
  rintro ⟨row⟩
  let f (i : ℕ) := if h : i-1<n then (row.val ⟨i-1,h⟩).val else 0
  have fits (i : ℕ) (lo : 2^2251<i) (hi : i≤2^2991) : i-1<n := by omega
  have site (i : ℕ) (lo : 2^2251<i) (hi : i≤2^2991) : f i∈Set.range (fun k : Fin n => (row.val k).val) := by
    exact ⟨⟨i-1,fits i lo hi⟩,by simp [f,fits i lo hi]⟩
  let R := fun x : ℕ => x∈Set.range (fun k : Fin n => (row.val k).val)
  have full : ListTripleBridge.Unique R := (list_B3_iff_upstream R).2 row.property.2
  have localB : ListTripleBridge.Unique (fun x => ∃i,2^2251<i ∧ i≤2^2991 ∧ f i=x) := by
    intro xs ys hxs hys a b eq
    apply full xs ys _ _ a b eq
    · intro x hx
      obtain ⟨i,lo,hi,rfl⟩ := hxs x hx
      exact site i lo hi
    · intro x hx
      obtain ⟨i,lo,hi,rfl⟩ := hys x hx
      exact site i lo hi
  have localI (i j : ℕ) (il : 2^2251<i) (ih : i≤2^2991) (jl : 2^2251<j) (jh : j≤2^2991)
      (eq : f i=f j) : i=j := by
    let u : Fin n := ⟨i-1,fits i il ih⟩
    let v : Fin n := ⟨j-1,fits j jl jh⟩
    have same : (row.val u).val=(row.val v).val := by simpa [f,u,v,fits i il ih,fits j jl jh] using eq
    have k := congrArg Fin.val (row.property.1.injective same)
    change i-1=j-1 at k
    omega
  obtain ⟨i,lo,hi,bad⟩ := ShortRmsCubicPrice.explicit f localI localB
  have hi' := fits i lo hi
  have fact := (row.val ⟨i-1,hi'⟩).isLt
  have deadline := bounded (i-1) hi'
  have idx : i-1+1=i := by omega
  rw [idx] at deadline
  simp only [f,dif_pos hi'] at bad
  have v : (row.val ⟨i-1,hi'⟩).val≤cap (i-1) := by omega
  have u := Nat.mul_le_mul_left 2 v
  omega

theorem test_false : prefixExists (fun i => 3*(i+1)^3/2) (2^2991)=false := by
  have no := empty (fun i => 3*(i+1)^3/2) (2^2991) (Nat.le_refl _)
    (fun j _ => Nat.mul_div_le _ _)
  cases h : prefixExists (fun i => 3*(i+1)^3/2) (2^2991) with
  | false => rfl
  | true => exact False.elim (no ((prefixExists_spec _ _).1 h))

end Erdos41.ShortRmsPrefix
#print axioms Erdos41.ShortRmsPrefix.empty
#print axioms Erdos41.ShortRmsPrefix.test_false
