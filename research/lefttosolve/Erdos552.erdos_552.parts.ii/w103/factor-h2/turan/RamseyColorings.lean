import RamseyWitness
import CycleCopies

/-! Near-square-root lower witnesses for the quadrilateral-versus-star Ramsey
number, with ordinary graph copies in both colors. -/
namespace Ramsey552.RamseyColorings
open SimpleGraph EdgePentagons SimpleFour CycleCopies RegularOrders

abbrev Star (m : Nat) := completeBipartiteGraph (Fin 1) (Fin m)

theorem no_blue {m k : Nat} (g : Graph (Fin (m+k))) (reg : Degree g k) :
    (Star m).Free (asSimple g)ᶜ := by
  rintro ⟨star⟩
  apply RamseyWitness.excludes_blue_star reg
  refine ⟨star (Sum.inl 0),fun i => star (Sum.inr i),?_,?_⟩
  · intro i j eq
    exact Sum.inr_injective (star.injective eq)
  · intro i
    have redBlue := star.toHom.map_adj (show (Star m).Adj (Sum.inl 0) (Sum.inr i) by
      simp [Star,completeBipartiteGraph])
    exact redBlue

/-- A coloring on N restricting to an avoiding coloring on every smaller host. -/
theorem restrict {N n m : Nat} (G : SimpleGraph (Fin N)) (small : n≤N)
    (red : (cycleGraph 4).Free G) (blue : (Star m).Free Gᶜ) :
    ∃ C : SimpleGraph (Fin n), (cycleGraph 4).Free C ∧ (Star m).Free Cᶜ := by
  let inc : Fin n ↪ Fin N := ⟨fun x=>⟨x.val,Nat.lt_of_lt_of_le x.isLt small⟩,
    fun _ _ eq => Fin.ext (congrArg (fun z : Fin N => z.val) eq)⟩
  let C := G.comap inc
  let emb : C ↪g G := SimpleGraph.Embedding.comap inc G
  exact ⟨C,fun h => red (h.trans ⟨emb.toCopy⟩),
    fun h => blue (h.trans ⟨(SimpleGraph.Embedding.complEquiv emb).toCopy⟩)⟩

theorem explicit {m p : Nat} (prime : TruncatedOrders.Prime p)
    (large : 6≤m.sqrt) (above : m.sqrt+2≤p) (near : p≤2*m.sqrt) :
    ∃ k : Nat, 2≤k ∧ k%2=0 ∧ m.sqrt≤k+(p-m.sqrt)+2 ∧
      ∀ n≤m+k, ∃ C : SimpleGraph (Fin n), (cycleGraph 4).Free C ∧ (Star m).Free Cᶜ := by
  obtain ⟨k,g,two,even,reg,_,quality⟩ := RamseyWitness.from_prime prime large above near
  exact ⟨k,two,even,quality,fun _ small => restrict (asSimple g) small (native_free g) (no_blue g reg)⟩

theorem every_large (primes : ∀ D : Nat, 0<D → ∃ A, ∀ s, A≤s →
    ∃ p, TruncatedOrders.Prime p ∧ s<p ∧ D*p≤(D+1)*s) (d : Nat) (positive : 0<d) :
    ∃ B, ∀ m≥B, ∃ k : Nat, 2≤k ∧ k%2=0 ∧ d*m.sqrt≤(d+1)*(k+4) ∧
      ∀ n≤m+k, ∃ C : SimpleGraph (Fin n), (cycleGraph 4).Free C ∧ (Star m).Free Cᶜ := by
  obtain ⟨B,all⟩ := RamseyWitness.every_large primes d positive
  refine ⟨B,?_⟩
  intro m large
  obtain ⟨k,g,two,even,reg,_,quality⟩ := all m large
  exact ⟨k,two,even,quality,fun _ small => restrict (asSimple g) small (native_free g) (no_blue g reg)⟩

#print axioms no_blue
#print axioms restrict
#print axioms explicit
#print axioms every_large
end Ramsey552.RamseyColorings
