import TwoUniversalLines

open Finset

namespace Erdos19Packing

/-- For three lines of size t on a common point, all lines through the
point are counted by the triple intersection. In each of the three pair
counts, the lines off that pencil occupy at most (t−1)² cells. -/
theorem pencil_pair_cost {n t : ℕ} (K S : Finset (Finset (Fin n)))
    (sub : S ⊆ K) (ht : 2 ≤ t) (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {x y z : Finset (Fin n)} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (rx : x.card = t) (ry : y.card = t) (rz : z.card = t)
    {p : Fin n} (px : p ∈ x) (py : p ∈ y) (pz : p ∈ z) :
    (S.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)).card +
      (S.filter (fun A => (x ∩ A).Nonempty ∧ (z ∩ A).Nonempty)).card +
      (S.filter (fun A => (y ∩ A).Nonempty ∧ (z ∩ A).Nonempty)).card ≤
      2 * ((n - 1) / (t - 1)) + 3 * ((t - 1) * (t - 1)) +
        (S.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty ∧ (z ∩ A).Nonempty)).card := by
  classical
  let P := S.filter (fun C => p ∈ C)
  have degree : P.card ≤ (n - 1) / (t - 1) := pencil_degree_bound S ht
    (fun A hA => size A (sub hA)) (fun A hA B hB => linear A (sub hA) B (sub hB)) p
  have hit {A B : Finset (Fin n)} (pA : p ∈ A) (pB : p ∈ B) : (A ∩ B).Nonempty :=
    ⟨p, mem_inter.mpr ⟨pA,pB⟩⟩
  have each (A B : Finset (Fin n)) (aK : A ∈ K) (bK : B ∈ K) (ne : A ≠ B)
      (rA : A.card = t) (rB : B.card = t) (pA : p ∈ A) (pB : p ∈ B) :
      (S.filter (fun C => (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty)).card ≤
        P.card + (t - 1) * (t - 1) := by
    let pred (C : Finset (Fin n)) := (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty
    let H := S.filter pred
    let W := K.filter pred
    have aW : A ∈ W := mem_filter.mpr ⟨aK, hit pA pA, hit pB pA⟩
    have bW : B ∈ W := mem_filter.mpr ⟨bK, hit pA pB, hit pB pB⟩
    have bound := two_transversals W
      (fun C hC D hD => linear C (mem_filter.mp hC).1 D (mem_filter.mp hD).1)
      aW bW ne pA pB (fun C hC => (mem_filter.mp hC).2.1) (fun C hC => (mem_filter.mp hC).2.2)
    rw [rA,rB] at bound
    have off : H.filter (fun C => p ∉ C) ⊆ W.filter (fun C => p ∉ C) := by
      intro C hC
      obtain ⟨inH, hp⟩ := mem_filter.mp hC
      obtain ⟨inS, prop⟩ := mem_filter.mp inH
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub inS,prop⟩,hp⟩
    have onP : H.filter (fun C => p ∈ C) ⊆ P := by
      intro C hC
      obtain ⟨inH, hp⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨(mem_filter.mp inH).1,hp⟩
    calc
      H.card = _ := (card_filter_add_card_filter_not (s := H) (p := fun C => p ∈ C)).symm
      _ ≤ _ := Nat.add_le_add (card_le_card onP) ((card_le_card off).trans bound)
  have triple : P ⊆ S.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty ∧ (z ∩ A).Nonempty) := by
    intro C hC
    obtain ⟨inS, hp⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨inS,hit px hp,hit py hp,hit pz hp⟩
  have tcap := card_le_card triple
  have xycap := each x y hx hy xy rx ry px py
  have xzcap := each x z hx hz xz rx rz px pz
  have yzcap := each y z hy hz yz ry rz py pz
  omega

end Erdos19Packing
