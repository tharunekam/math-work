import ThreeFourSix
import FourSixGraph

namespace EricksonFamily.ThreeFourSix

open Finset

theorem layout_join {n k m l : Nat} (h : Layout n k) (q : Layout m l) :
    Layout (n+m) (k+l+n*m) := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  obtain ⟨a',b',e',cap',eq'⟩ := q
  refine ⟨a+a',b+b',e+e',by simp only [Nat.mul_add]; omega,?_⟩
  rw [triangle_sum]
  simp only [Nat.mul_add]
  omega

private theorem spectrum_triple {n : Nat} (hn : n≤3) :
    Layout n (if 2≤n then 1 else 0) := by
  have vals : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases vals with rfl | rfl | rfl | rfl
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨1,0,0,by decide,rfl⟩

private theorem monochrome_triple : Indexed.Realized Layout 3 1 := by
  apply Indexed.of_fin
  let pal (S : Finset (Fin 3)) : Finset (Fin 1) := if 2≤S.card then univ else ∅
  refine ⟨{edge := fun _ _ => some 0, symm := fun _ _ => rfl,
           colored := fun _ _ _ => ⟨0,rfl⟩, palette := pal, mem := ?_, full := ?_, spec := ?_}⟩
  · intro S z
    constructor
    · intro mem
      have big : 2≤S.card := by
        by_contra h
        simp [pal,h] at mem
      obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp big
      exact ⟨u,hu,v,hv,ne,congrArg some (Subsingleton.elim (0 : Fin 1) z)⟩
    · rintro ⟨u,hu,v,hv,ne,_⟩
      have big : 2≤S.card := Finset.one_lt_card.mpr ⟨u,hu,v,hv,ne⟩
      simpa only [pal, if_pos big] using (Finset.mem_univ z)
  · simp [pal]
  · intro S
    have size : S.card≤3 := by simpa using Finset.card_le_univ S
    have card : (pal S).card=(if 2≤S.card then 1 else 0) := by
      by_cases n : 2≤S.card <;> simp [pal,n]
    rw [card]
    exact spectrum_triple size

private theorem cube {n k : Nat} (p : Nonempty (Pattern (Fin n) (Fin k))) (small : n≤6) :
    Indexed.Realized Layout n k := by
  obtain ⟨p⟩ := p
  apply Indexed.of_fin
  refine ⟨Indexed.ofPattern p (fun S => ?_)⟩
  have sz := Finset.card_le_univ S
  simp only [Fintype.card_fin] at sz
  obtain ⟨b,e,cap,eq⟩ := FourSix.small_layout (p.spec S) (by omega)
  exact ⟨0,b,e,by omega,by omega⟩

theorem realize {n k : Nat} (h : Layout n k) : Indexed.Realized Layout n k := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  have hz : Layout 0 0 := ⟨0,0,0,by decide,rfl⟩
  have ho : Layout 1 0 := ⟨0,0,0,by decide,rfl⟩
  have empty := Indexed.trivial_realized hz ho (n:=0) (by decide)
  have single := Indexed.trivial_realized hz ho (n:=1) (by decide)
  have p : Supports (Indexed.Realized Layout) 3 2 := ⟨1,monochrome_triple,rfl⟩
  have q : Supports (Indexed.Realized Layout) 4 3 := ⟨3,cube EricksonXor.prefix4 (by decide),rfl⟩
  have r : Supports (Indexed.Realized Layout) 6 8 := ⟨7,cube EricksonXor.prefix6 (by decide),rfl⟩
  exact combine_layout empty single (Indexed.join_realized layout_join) p q r cap eq

theorem avoid16_of_layout {n c : Nat} (hc : 16<c) (h : Layout n (c-2)) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c 16 := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  have h' : Layout n (c-2) := ⟨a,b,e,cap,eq⟩
  have cs : c-2+1+1=c := by omega
  have order := budget_of_loss (n:=n) (k:=c-2) (c:=c) (loss:=2*a+3*b+8*e) (by omega)
    (Nat.sub_le _ _) (by omega) (by omega) (by omega)
  have result := Indexed.avoid (realize h') (b:=1) (d:=14) (by simpa only [cs] using order.2)
    order.1 (by omega) (by decide) (by decide) no_fourteen
  simpa only [cs] using result

end EricksonFamily.ThreeFourSix
