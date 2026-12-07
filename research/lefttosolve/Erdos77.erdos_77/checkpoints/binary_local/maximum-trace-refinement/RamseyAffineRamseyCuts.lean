import RamseyAllWidthRamsey

namespace Erdos77Traces

open Finset SimpleGraph

/-- An affine witness for each possible maximum-clique size gives a
degree exclusion in every actual diagonal Ramsey avoider. -/
theorem degree_lt_of_affine_cuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k K : ℕ)
    (cuts : ∀ m<k, m+(classicalRamsey (m+1) (k+1)-1)<K ∨ ∃ d≤m,∃ s : ℕ,
      m.choose (s+1)*(classicalRamsey (m-(s+1)+1) (k+1)-1) +
        (m*(diagonalRamsey k-1))*d.choose s <
      (K-m)*(d.choose (s+1)+(m-d)*d.choose s))
    (v : V) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v<K := by
  classical
  let S := G.neighborFinset v
  let family := S.powerset.filter (fun J : Finset V => G.IsClique (J : Set V))
  have ne : family.Nonempty := ⟨∅,by simp [family]⟩
  obtain ⟨I,member,maxval⟩ := Finset.exists_max_image family Finset.card ne
  have data := Finset.mem_filter.mp member
  have inside : I⊆S := Finset.mem_powerset.mp data.1
  have clique : G.IsClique (I : Set V) := data.2
  have maximal : ∀ J⊆S,G.IsClique (J : Set V) → J.card≤I.card :=
    fun J incl ok => maxval J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr incl,ok⟩)
  have mk : I.card<k := by
    by_contra! large
    have core : G.IsNClique I.card I := ⟨clique,rfl⟩
    have hit := core.insert (fun x hx =>
      by simpa only [S,SimpleGraph.mem_neighborFinset] using inside hx)
    exact (SimpleGraph.CliqueFree.mono (by omega : k+1≤I.card+1) red) _ hit
  have total : S.card=G.degree v := SimpleGraph.card_neighborFinset_eq_degree ..
  rcases cuts I.card mk with direct | ⟨d,dm,s,bad⟩
  · have cap := face_bound G S I I k inside clique maximal (fun _ h => h) blue
    have eq : face G S I I=S\I := by simp [face]
    rw [eq,Finset.card_sdiff_of_subset inside] at cap
    have small := Finset.card_le_card inside
    omega
  have upper := affine_ramsey_population G k d s v I dm inside clique maximal red blue
  by_contra! big
  have floor : K-I.card≤(S\I).card := by
    rw [Finset.card_sdiff_of_subset inside,total]
    omega
  have lower := Nat.mul_le_mul_right (d.choose (s+1)+(I.card-d)*d.choose s) floor
  exact (Nat.not_lt_of_ge (lower.trans upper)) bad

/-- Kernel-checkable finite sufficient conditions for a canonical
successor bound with arbitrary actual off-diagonal inputs. -/
theorem successor_from_affine_cuts (k K : ℕ) (positive : 0<k)
    (cuts : ∀ m<k, m+(classicalRamsey (m+1) (k+1)-1)<K ∨ ∃ d≤m,∃ s : ℕ,
      m.choose (s+1)*(classicalRamsey (m-(s+1)+1) (k+1)-1) +
        (m*(diagonalRamsey k-1))*d.choose s <
      (K-m)*(d.choose (s+1)+(m-d)*d.choose s)) :
    diagonalRamsey (k+1)≤2*K := by
  classical
  have base := Erdos77Bounds.le_diagonalRamsey (k+1)
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  let v : Fin (diagonalRamsey (k+1)-1) := ⟨0,by omega⟩
  have a := degree_lt_of_affine_cuts G k K cuts v red blue
  have b := degree_lt_of_affine_cuts Gᶜ k K cuts v blue (by simpa using red)
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at b
  have degree := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at degree
  omega

end Erdos77Traces

#print axioms Erdos77Traces.degree_lt_of_affine_cuts
#print axioms Erdos77Traces.successor_from_affine_cuts
