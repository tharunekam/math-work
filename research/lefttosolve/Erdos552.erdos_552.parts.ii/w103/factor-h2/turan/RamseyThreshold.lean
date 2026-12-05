import RamseyColorings

/-! The Ramsey threshold for the two concrete forbidden graphs. Its definition is
definitionally equal to graphRamsey in the platform's formal-conjectures source. -/
namespace Ramsey552.RamseyThreshold
open SimpleGraph RamseyColorings

/-- A center of large degree supplies distinct leaves of the required star. -/
theorem blue_of_degree {N m : Nat} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (u : Fin N) (large : m≤G.degree u) : (RamseyColorings.Star m).IsContained G := by
  classical
  let e := Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree u)
  let ix : Fin m → Fin (G.degree u) := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt large⟩
  let leaf (i : Fin m) : Fin N := (e.symm (ix i)).val
  have edge (i : Fin m) : G.Adj u (leaf i) := (e.symm (ix i)).property
  have distinct {i j : Fin m} (eq : leaf i=leaf j) : i=j :=
    Fin.ext (congrArg (fun z : Fin (G.degree u) => z.val) (e.symm.injective (Subtype.ext eq)))
  let f : Fin 1 ⊕ Fin m → Fin N := Sum.elim (fun _ => u) leaf
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro a b adj
    cases a with
    | inl x =>
      cases b with
      | inl y => simp [RamseyColorings.Star,completeBipartiteGraph] at adj
      | inr j => exact edge j
    | inr i =>
      cases b with
      | inl y => exact (edge i).symm
      | inr j => simp [RamseyColorings.Star,completeBipartiteGraph] at adj
  · intro a b eq
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
      | inr j => exact ((edge j).ne eq).elim
    | inr i =>
      cases b with
      | inl y => exact ((edge i).ne eq.symm).elim
      | inr j => exact congrArg Sum.inr (distinct eq)

def Forces (m N : Nat) : Prop :=
  ∀ G : SimpleGraph (Fin N), (cycleGraph 4).IsContained G ∨ (RamseyColorings.Star m).IsContained Gᶜ

/-- Nonemptiness is needed for a lower bound on the natural infimum. -/
theorem nonempty (m : Nat) : {N | Forces m N}.Nonempty := by
  classical
  let N := 2*m+2
  refine ⟨N,?_⟩
  intro G
  by_cases red : (cycleGraph 4).IsContained G
  · exact Or.inl red
  right
  by_contra blue
  have high (v : Fin N) : m+2≤G.degree v := by
    have less : Gᶜ.degree v<m := by
      by_contra! h
      exact blue (blue_of_degree Gᶜ v h)
    rw [SimpleGraph.degree_compl,Fintype.card_fin] at less
    have cap := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at cap
    dsimp [N] at *
    omega
  let a : Fin N := ⟨0,by dsimp [N];omega⟩
  let b : Fin N := ⟨1,by dsimp [N];omega⟩
  have ab : a≠b := by intro eq; have := congrArg Fin.val eq; change 0=1 at this; omega
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  have overlap : (A∩B).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,bx⟩ := Finset.mem_inter.mp hx
    obtain ⟨ay,by'⟩ := Finset.mem_inter.mp hy
    exact GraphCut.common_neighbor_unique G red ab ((G.mem_neighborFinset a x).mp ax)
      ((G.mem_neighborFinset b x).mp bx) ((G.mem_neighborFinset a y).mp ay) ((G.mem_neighborFinset b y).mp by')
  have cap : (A∪B).card≤N := by simpa using Finset.card_le_univ (A∪B)
  have sum := Finset.card_union_add_card_inter A B
  have ca : A.card=G.degree a := G.card_neighborFinset_eq_degree a
  have cb : B.card=G.degree b := G.card_neighborFinset_eq_degree b
  have ha := high a
  have hb := high b
  dsimp only [N] at cap
  omega

noncomputable def threshold (m : Nat) : Nat := sInf {N | Forces m N}

theorem lower {m k : Nat} (avoid : ∀ n≤m+k,
    ∃ C : SimpleGraph (Fin n), (cycleGraph 4).Free C ∧ (RamseyColorings.Star m).Free Cᶜ) :
    m+k+1≤threshold m := by
  apply le_csInf (nonempty m)
  intro n hn
  by_contra! small
  obtain ⟨C,red,blue⟩ := avoid n (by omega)
  exact (hn C).elim red blue

theorem prime_bound {m p : Nat} (prime : TruncatedOrders.Prime p)
    (large : 6≤m.sqrt) (above : m.sqrt+2≤p) (near : p≤2*m.sqrt) :
    m+m.sqrt≤threshold m+(p-m.sqrt)+1 := by
  obtain ⟨k,_,_,quality,avoid⟩ := RamseyColorings.explicit prime large above near
  have h := lower avoid
  omega

#print axioms nonempty
#print axioms lower
#print axioms prime_bound
end Ramsey552.RamseyThreshold
