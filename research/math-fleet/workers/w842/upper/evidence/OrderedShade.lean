import OrderedSums

namespace EricksonOrderedSums

/-- Give the anchors symmetric colors in Fin k. On a distinct pair the
one-based color is exactly the sum of its two anchor positions. -/
theorem shade_realizes (k : Nat) (hk : 5 ≤ k) :
    ∃ N : Nat, 0<N ∧ N≤k ∧ ∃ (x : Fin N → Nat) (shade : Fin N → Fin N → Fin k),
      (∀ i j, i<j → x i<x j) ∧ (∀ i j, shade i j=shade j i) ∧
      (∀ z, ∃ i j, i≠j ∧ shade i j=z) ∧
      (∀ i j, i≠j → (shade i j).val+1=x i+x j) := by
  obtain ⟨n,hn,nk,x,inc,bounded,onto⟩ := realize k hk
  let shade (i j : Fin (n+1)) : Fin k :=
    ⟨(x i.val+x j.val-1)%k,Nat.mod_lt _ (by omega)⟩
  have label (i j : Fin (n+1)) (ne : i≠j) : (shade i j).val+1=x i.val+x j.val := by
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    have limits : 1≤x i.val+x j.val ∧ x i.val+x j.val≤k := by
      by_cases less : i.val<j.val
      · exact bounded _ _ less (by have := j.isLt; omega)
      · have other := bounded j.val i.val (by omega) (by have := i.isLt; omega)
        rwa [Nat.add_comm (x j.val) (x i.val)] at other
    change (x i.val+x j.val-1)%k+1=x i.val+x j.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨n+1,by omega,nk,fun i => x i.val,shade,?_,?_,?_,label⟩
  · intro i j lt
    exact inc _ _ lt (by have := j.isLt; omega)
  · intro i j
    apply Fin.ext
    change (x i.val+x j.val-1)%k=(x j.val+x i.val-1)%k
    rw [Nat.add_comm (x i.val) (x j.val)]
  · intro z
    obtain ⟨a,b,lt,top,hit⟩ := onto (z.val+1) (by omega) (by have := z.isLt; omega)
    let i : Fin (n+1) := ⟨a,by omega⟩
    let j : Fin (n+1) := ⟨b,by omega⟩
    have ne : i≠j := by
      intro eq
      have bad := congrArg Fin.val eq
      change a=b at bad
      omega
    refine ⟨i,j,ne,Fin.ext ?_⟩
    have h := label i j ne
    change (shade i j).val+1=x a+x b at h
    omega

end EricksonOrderedSums
