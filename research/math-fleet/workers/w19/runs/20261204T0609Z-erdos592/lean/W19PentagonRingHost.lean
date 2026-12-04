/- SPDX-License-Identifier: Apache-2.0
Represent six interacting pentagons over one actual edge of a principal countergraph.
The 17 roles do not assume distinct intermediate vertices across different pentagons.
-/
import W19SixCycleOrWagner
namespace W19PentagonRingHost
open Ordinal Set
universe u
noncomputable section
def ci (i : Fin 5) : Fin 17 := ⟨2+i.val,by omega⟩
def xi (i : Fin 5) : Fin 17 := ⟨7+i.val,by omega⟩
def zi (i : Fin 5) : Fin 17 := ⟨12+i.val,by omega⟩

def frame {V : Type u} (a b : V) (c x z : Fin 5 → V) : Fin 17 → V :=
  ![a,b,c 0,c 1,c 2,c 3,c 4,x 0,x 1,x 2,x 3,x 4,z 0,z 1,z 2,z 3,z 4]

private theorem coords {V : Type u} (a b : V) (c x z : Fin 5→V) (i : Fin 5) :
    frame a b c x z (ci i)=c i ∧ frame a b c x z (xi i)=x i ∧ frame a b c x z (zi i)=z i := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem realize {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    ∃ f : Fin 17→V,Set.range f⊆S ∧ (G.comap f).CliqueFree 3 ∧ (G.comap f).Adj 0 1 ∧
      (∀ i : Fin 5,(G.comap f).Adj 0 (xi i) ∧ (G.comap f).Adj (xi i) (ci i) ∧
        (G.comap f).Adj (ci i) (zi i) ∧ (G.comap f).Adj (zi i) 1) ∧
      ∀ i : Fin 5,(G.comap f).Adj (ci i) (ci (i+1)) := by
  classical
  obtain ⟨W,ws,hw,opp⟩ := W19PrincipalPentagons.centers nz hV G free S full no
  have edge : ∃ a∈W,∃ b∈W,G.Adj a b := by
    by_contra! none
    exact no W ws (fun x hx y hy _ => none x hx y hy) hw
  obtain ⟨a,aw,b,bw,ab⟩ := edge
  obtain ⟨T,ts,ht,all⟩ := opp a aw b bw ab
  have inner : ∃ e : SimpleGraph.cycleGraph 5 ↪g G,Set.range e⊆T := by
    by_contra none
    obtain ⟨I,it,ind,eq⟩ := W19PrincipalPentagons.independent nz hV G free T ht none
    exact no I (it.trans ts) ind eq
  obtain ⟨e,et⟩ := inner
  have each (i : Fin 5) := all (e i) (et ⟨i,rfl⟩)
  choose pet zero one three sub using each
  let c (i : Fin 5) := e i
  let x (i : Fin 5) := pet i 4
  let z (i : Fin 5) := pet i 2
  let f := frame a b c x z
  have memC (i : Fin 5) : c i∈S := ts (et ⟨i,rfl⟩)
  have memX (i : Fin 5) : x i∈S := sub i ⟨4,rfl⟩
  have memZ (i : Fin 5) : z i∈S := sub i ⟨2,rfl⟩
  have fs : Set.range f⊆S := by
    rintro y ⟨j,rfl⟩
    fin_cases j <;> first | exact ws aw | exact ws bw | apply memC | apply memX | apply memZ
  have tf : (G.comap f).CliqueFree 3 := by
    intro K hK
    obtain ⟨u,v,w,uv,uw,vw,_⟩ := SimpleGraph.is3Clique_iff.mp hK
    exact free {f u,f v,f w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
  refine ⟨f,fs,tf,ab,?_,?_⟩
  · intro i
    change G.Adj a (f (xi i)) ∧ G.Adj (f (xi i)) (f (ci i)) ∧
      G.Adj (f (ci i)) (f (zi i)) ∧ G.Adj (f (zi i)) b
    obtain ⟨C,X,Z⟩ := coords a b c x z i
    dsimp only [f] at *
    rw [C,X,Z,←zero i,←one i]
    change G.Adj (pet i 0) (pet i 4) ∧ G.Adj (pet i 4) (e i) ∧
      G.Adj (e i) (pet i 2) ∧ G.Adj (pet i 2) (pet i 1)
    rw [←three i]
    exact ⟨(pet i).map_rel_iff.mpr (by decide),(pet i).map_rel_iff.mpr (by decide),
      (pet i).map_rel_iff.mpr (by decide),(pet i).map_rel_iff.mpr (by decide)⟩
  · intro i
    change G.Adj (frame a b c x z (ci i)) (frame a b c x z (ci (i+1)))
    rw [(coords a b c x z i).1,(coords a b c x z (i+1)).1]
    exact e.map_rel_iff.mpr ((show ∀ i : Fin 5,(SimpleGraph.cycleGraph 5).Adj i (i+1) by decide) i)
end
end W19PentagonRingHost
