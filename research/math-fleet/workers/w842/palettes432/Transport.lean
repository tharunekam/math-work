import Realized
import AnchorStock
import Size

namespace EricksonFamily

open Finset

private theorem avoid_pattern {V C : Type} [Fintype V] [Fintype C]
    (p : Pattern V C) {d b : Nat} (budget : Fintype.card V≤2*(Fintype.card C+b+1))
    (nv : 0<Fintype.card V) (kc : 0<Fintype.card C) (hb : b≤1)
    (hd : 0<d) (gap : ∀ t, ¬Spec t d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (Fintype.card C+b+1) (d+b+1) := by
  classical
  let vi := Fintype.equivFin V
  let ci := Fintype.equivFin C
  let shade (i j : Fin (Fintype.card V)) :=
    ((p.edge (vi.symm i) (vi.symm j)).map ci).getD ⟨0,kc⟩
  have shade_of {u v : V} {z : C} (e : p.edge u v=some z) :
      shade (vi u) (vi v)=ci z := by simp [shade,e]
  apply EricksonUpper.Anchors.avoid_from_anchors budget nv hb hd shade
  · intro i j
    dsimp only [shade]
    rw [p.symm (vi.symm i) (vi.symm j)]
  · intro z
    have hz : ci.symm z ∈ p.palette univ := by rw [p.full]; exact mem_univ _
    obtain ⟨u,_,v,_,ne,he⟩ := (p.mem _ _).mp hz
    exact ⟨vi u,vi v,vi.injective.ne ne,by simpa using shade_of he⟩
  · intro A S hs eq
    let U := (univ : Finset V).filter (fun v => A (vi v))
    have inU (v : V) : v∈U ↔ A (vi v) := by simp [U]
    have same : S = (p.palette U).map ci.toEmbedding := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,j,hj,ne,he⟩ := (hs z).mp hz
        let u := vi.symm i
        let v := vi.symm j
        have uv : u≠v := fun e => ne (vi.symm.injective e)
        obtain ⟨w,hw⟩ := p.colored u v uv
        have uw : u∈U := (inU u).mpr (by simpa [u] using hi)
        have vw : v∈U := (inU v).mpr (by simpa [v] using hj)
        have c : ci w=z := by
          calc
            ci w = shade (vi u) (vi v) := (shade_of hw).symm
            _ = z := by simpa [u,v] using he
        exact Finset.mem_map.mpr ⟨w,(p.mem _ _).mpr ⟨u,uw,v,vw,uv,hw⟩,c⟩
      · intro hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨u,hu,v,hv,ne,he⟩ := (p.mem U w).mp hw
        exact (hs _).mpr ⟨vi u,(inU u).mp hu,vi v,(inU v).mp hv,vi.injective.ne ne,shade_of he⟩
    rw [same,Finset.card_map] at eq
    exact gap U.card (eq ▸ p.spec U)

theorem avoid_realized {n k d b : Nat} (real : Realized n k) (budget : n≤2*(k+b+1))
    (nv : 0<n) (kc : 0<k) (hb : b≤1) (hd : 0<d) (gap : ∀ t, ¬Spec t d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  cases real with
  | ofPattern p => exact avoid_pattern p budget nv kc hb hd gap

end EricksonFamily
