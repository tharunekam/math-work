import FourSixClassification
import IndexedRealized
import CubeBlocks
import LayoutCompose

namespace EricksonFamily.FourSix

open Indexed

theorem layout_join {n k m l : Nat} (h : Layout n k) (h' : Layout m l) :
    Layout (n+m) (k+l+n*m) := by
  obtain ⟨a,b,cap,eq⟩ := h
  obtain ⟨e,d,cap',eq'⟩ := h'
  refine ⟨a+e,b+d,by simp only [Nat.mul_add]; omega,?_⟩
  rw [triangle_sum]
  simp only [Nat.mul_add]
  omega

/-- A block of order at most six has no surviving seven- or eight-point piece. -/
theorem small_layout {n k : Nat} (h : Spec n k) (small : n≤6) : Layout n k := by
  obtain ⟨a,b,e,d,cap,eq⟩ := h
  have he : e = 0 := by omega
  have hd : d = 0 := by omega
  subst e
  subst d
  refine ⟨a,b,by omega,?_⟩
  simpa [triangle] using eq

private theorem refine_block {n k : Nat} (h : Nonempty (Pattern (Fin n) (Fin k)))
    (small : n≤6) : Indexed.Realized Layout n k := by
  obtain ⟨p⟩ := h
  apply Indexed.of_fin
  refine ⟨Indexed.ofPattern p (fun S => small_layout (p.spec S) ?_)⟩
  have hs := Finset.card_le_univ S
  simp only [Fintype.card_fin] at hs
  omega

theorem realize {n k : Nat} (h : Layout n k) : Indexed.Realized Layout n k := by
  obtain ⟨a,b,cap,eq⟩ := h
  have hz : Layout 0 0 := ⟨0,0,by decide,rfl⟩
  have ho : Layout 1 0 := ⟨0,0,by decide,rfl⟩
  have empty := Indexed.trivial_realized hz ho (n:=0) (by decide)
  have single := Indexed.trivial_realized hz ho (n:=1) (by decide)
  have p : Supports (Indexed.Realized Layout) 4 3 :=
    ⟨3,refine_block EricksonXor.prefix4 (by decide),rfl⟩
  have q : Supports (Indexed.Realized Layout) 6 8 :=
    ⟨7,refine_block EricksonXor.prefix6 (by decide),rfl⟩
  have r : Supports (Indexed.Realized Layout) 1 0 := ⟨0,single,rfl⟩
  apply combine_layout empty single (Indexed.join_realized layout_join) p q r
    (a:=a) (b:=b) (e:=0)
  · simpa using cap
  · simpa using eq

theorem avoids {c m h : Nat} (hc : 4≤c) (hm : 3 ≤ m) (mc : m<c) (sh : h=1 ∨ h=2)
    (full : c-h ∉ gaps) (gap : m-h ∈ gaps) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨n,hn⟩ := (classification (c-h)).mpr full
  obtain ⟨a,b,cap,eq⟩ := hn
  have hn' : Layout n (c-h) := ⟨a,b,cap,eq⟩
  have order := budget_of_loss (n:=n) (k:=c-h) (c:=c) (loss:=3*a+8*b) (by omega)
    (Nat.sub_le _ _) hc (by omega) (by omega)
  have hbounds : 1≤h ∧ h≤2 := by omega
  let b' := h-1
  have cs : c-h+b'+1=c := by dsimp [b']; omega
  have ms : m-h+b'+1=m := by dsimp [b']; omega
  have miss (i : Nat) : ¬Layout i (m-h) := fun data => (classification _).mp ⟨i,data⟩ gap
  have result := Indexed.avoid (realize hn') (b:=b') (by simpa only [cs] using order.2)
    order.1 (by omega) (by dsimp [b']; omega) (by omega) miss
  simpa only [cs,ms] using result

end EricksonFamily.FourSix
