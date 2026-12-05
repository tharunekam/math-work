import DisjointTransversals
import TwoUniversalLines

open Finset

namespace Erdos19Packing

/-- Count the edges of a bipartite incidence relation from both sides. -/
private theorem incidence_count {α β : Type*} (S : Finset α) (D : Finset β)
    (R : α → β → Prop) [DecidableRel R] {lo hi : ℕ}
    (left : ∀ y ∈ S, lo ≤ (D.filter (R y)).card)
    (right : ∀ a ∈ D, (S.filter (fun y => R y a)).card ≤ hi) :
    S.card * lo ≤ D.card * hi := by
  calc
    _ = ∑ _y ∈ S, lo := by simp
    _ ≤ ∑ y ∈ S, (D.filter (R y)).card := sum_le_sum left
    _ = ∑ y ∈ S, ∑ a ∈ D, if R y a then (1 : ℕ) else 0 := by simp [sum_boole]
    _ = ∑ a ∈ D, ∑ y ∈ S, if R y a then (1 : ℕ) else 0 := sum_comm
    _ = ∑ a ∈ D, (S.filter (fun y => R y a)).card := by simp [sum_boole]
    _ ≤ ∑ _a ∈ D, hi := sum_le_sum right
    _ = _ := by simp

/-- Every color must meet each mobile line if it cannot be inserted. Counting
those witnesses that miss the initial hole X gives a quadratic lower bound on
the size of the family. The common neighborhood is closed, so it includes X
itself, which is absent from the coloring. -/
theorem mobile_density_bound {n r k : ℕ} (K S : Finset (Finset (Fin n)))
    {X : Finset (Fin n)} (hX : X ∈ K) (hr : 2 ≤ r)
    (size : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (mobile : ∀ Y ∈ S, Y ∈ K.erase X ∧ (X ∩ Y).Nonempty)
    (c : Finset (Fin n) → Fin k)
    (blocked : ∀ Y ∈ S, ∀ i, ∃ A ∈ K.erase X, (Y ∩ A).Nonempty ∧ c A = i) :
    S.card * (k + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1))) ≤
      (K.card - 1 - ((K.erase X).filter (fun A => (X ∩ A).Nonempty)).card) * (r * r) := by
  classical
  let hits (Y A : Finset (Fin n)) := (Y ∩ A).Nonempty
  let D := (K.erase X).filter (fun A => ¬ hits X A)
  let M := (n - 1) / (r - 1) + (r - 1) * (r - 1)
  have dsize : D.card = K.card - 1 - ((K.erase X).filter (hits X)).card := by
    have eqn := card_filter_add_card_filter_not (s := K.erase X) (p := hits X)
    rw [card_erase_of_mem hX] at eqn
    dsimp only [D]
    omega
  change S.card * (k + 1 - M) ≤ (K.card - 1 - ((K.erase X).filter (hits X)).card) * (r * r)
  rw [← dsize]
  apply incidence_count S D hits
  · intro Y hYS
    obtain ⟨hYE, xy⟩ := mobile Y hYS
    have hYK := mem_of_mem_erase hYE
    let N := (K.erase X).filter (hits Y)
    have full : (univ : Finset (Fin k)) ⊆ N.image c := by
      intro i _
      obtain ⟨A, hA, hYA, hc⟩ := blocked Y hYS i
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hA,hYA⟩,hc⟩
    have many : k ≤ N.card := by
      simpa only [card_univ, Fintype.card_fin] using (card_le_card full).trans (card_image_le)
    let W := K.filter (fun A => hits X A ∧ hits Y A)
    have selfHit (A : Finset (Fin n)) (hA : A ∈ K) : hits A A := by
      have h : A.Nonempty := card_pos.mp (by rw [size A hA]; omega)
      simpa only [hits, inter_self] using h
    have xW : X ∈ W := mem_filter.mpr ⟨hX, selfHit X hX, by simpa only [hits, inter_comm Y X] using xy⟩
    have yW : Y ∈ W := mem_filter.mpr ⟨hYK, xy, selfHit Y hYK⟩
    obtain ⟨v,hv⟩ := xy
    have bound := common_neighborhood_budget W hr (fun A hA => (size A (mem_filter.mp hA).1).ge)
      (fun A hA B hB => linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
      xW yW (mem_erase.mp hYE).1.symm (mem_inter.mp hv).1 (mem_inter.mp hv).2
      (fun C hC => (mem_filter.mp hC).2.1) (fun C hC => (mem_filter.mp hC).2.2)
    rw [size X hX, size Y hYK] at bound
    have withX : insert X (N.filter (hits X)) ⊆ W := by
      intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact xW
      obtain ⟨inN, hxA⟩ := mem_filter.mp hA
      obtain ⟨inE, hyA⟩ := mem_filter.mp inN
      exact mem_filter.mpr ⟨mem_of_mem_erase inE,hxA,hyA⟩
    have fresh : X ∉ N.filter (hits X) := by
      intro h
      exact notMem_erase X _ (mem_filter.mp (mem_filter.mp h).1).1
    have cap := (card_le_card withX).trans bound
    rw [card_insert_of_notMem fresh] at cap
    have outside : N.filter (fun A => ¬ hits X A) = D.filter (hits Y) := by
      ext A
      simp only [D, N, mem_filter]
      tauto
    have split := card_filter_add_card_filter_not (s := N) (p := hits X)
    rw [outside] at split
    dsimp only [M]
    omega
  · intro A hA
    obtain ⟨hAE, misses⟩ := mem_filter.mp hA
    have disj : Disjoint X A := by
      by_contra hn
      exact misses (not_disjoint_iff_nonempty_inter.mp hn)
    let V := S.filter (fun Y => hits Y A)
    have memK (Y : Finset (Fin n)) (hY : Y ∈ V) : Y ∈ K :=
      mem_of_mem_erase (mobile Y (mem_filter.mp hY).1).1
    have bound := two_disjoint_transversals V X A disj
      (fun Y hY Z hZ => linear Y (memK Y hY) Z (memK Z hZ))
      (fun Y hY => (mobile Y (mem_filter.mp hY).1).2)
      (fun Y hY => by simpa only [hits, inter_comm A Y] using (mem_filter.mp hY).2)
    simpa only [size X hX, size A (mem_of_mem_erase hAE)] using bound

end Erdos19Packing
