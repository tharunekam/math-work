prelude
import CyclicPrefixFamily

namespace Erdos39.CyclicPoints

open CyclicPrimitive CyclicRuler CyclicPrefixFamily
open Arc122Arithmetic (scaleAt diameter)

private def index (j : Nat) := ((List.range 30).find? (fun i => scaleAt i=j)).getD 30

private theorem index_spec {j : Nat} (hl : 42≤j) (hh : j<72) :
    index j<30 ∧ scaleAt (index j)=j := by
  have cert : (List.range' 42 30).all (fun k => decide
    (index k<30 ∧ scaleAt (index k)=k))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp cert j
    (List.mem_range'.mpr ⟨j-42,by omega,by omega⟩))

private noncomputable def family : State 30 := Classical.choice exists_state
private noncomputable def row (j : Nat) := family.rows (index j)

private theorem good {j : Nat} (hl : 42≤j) (hh : j<72) : Good (index j) (row j) :=
  family.good (index j) (index_spec hl hh).1

private noncomputable def placed (j r : Nat) := 2^j+(offset (row j).origin r).toNat

noncomputable def points (j : Nat) := (row j).ranks.map (placed j)

private theorem mark_value {j r : Nat} :
    (placed j r : Int)=(2^j:Nat)+(offset (row j).origin r) := by
  unfold placed
  rw [Int.natCast_add,Int.toNat_of_nonneg (offset_bounds _ _).1]

theorem row_spec {j : Nat} (hl : 42≤j) (hh : j<72) :
    (points j).Nodup ∧ (points j).length=Arc123Arithmetic.quota j ∧
    ∀ x∈points j, 2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+322000000000000 := by
  have hs := index_spec hl hh
  have hg := good hl hh
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p:=hg.distinct)
    intro r t hr ht hne eq
    apply hne
    have h₁ := mark_value (j:=j) (r:=r)
    have h₂ := mark_value (j:=j) (r:=t)
    exact offset_injective (u:=(row j).origin) (hg.bounds r hr) (hg.bounds t ht) (by omega)
  constructor
  · rw [points,List.length_map,hg.size,hs.2,Arc123Arithmetic.quota,if_neg (by omega : j≠123)]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hv := mark_value (j:=j) (r:=r)
    have lo := (hg.inside r hr).1
    have hi := (hg.inside r hr).2
    have w₁ : width (index j)≤2^j := by
      calc
        width (index j) ≤ 2^scaleAt (index j) := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
        _ = 2^j := congrArg (2^·) hs.2
    have w₂ : width (index j)≤322000000000000+1 :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    rw [Nat.pow_succ]
    omega

private theorem gap_data {j a b : Nat} (ha : a∈points j) (hb : b∈points j) (hab : a<b) :
    ∃ r∈(row j).ranks, ∃ t∈(row j).ranks,
      a=placed j r ∧ b=placed j t ∧ offset (row j).origin r<offset (row j).origin t ∧
      (↑(b-a):Int)=offset (row j).origin t-offset (row j).origin r := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  have h₁ := mark_value (j:=j) (r:=r)
  have h₂ := mark_value (j:=j) (r:=t)
  exact ⟨r,hr,t,ht,rfl,rfl,by omega,by omega⟩

theorem gap_unique {j k a b c d : Nat} (jl : 42≤j) (jh : j<72) (kl : 42≤k) (kh : k<72)
    (ha : a∈points j) (hb : b∈points j) (hc : c∈points k) (hd : d∈points k)
    (hab : a<b) (hcd : c<d) (he : b-a=d-c) : j=k ∧ a=c ∧ b=d := by
  obtain ⟨r,hr,t,ht,ra,tb,hpos,h₁⟩ := gap_data ha hb hab
  obtain ⟨v,hv,z,hz,vc,zd,_,h₂⟩ := gap_data hc hd hcd
  have gj := good jl jh
  have gk := good kl kh
  obtain ⟨tz,rv⟩ := offset_gap_unique (u:=(row j).origin) (v:=(row k).origin) (gj.bounds t ht) (gj.bounds r hr)
    (gk.bounds z hz) (gk.bounds v hv) hpos (by omega)
  subst v; subst z
  have ij := index_spec jl jh
  have ik := index_spec kl kh
  have same := family.exclusive _ ij.1 _ ik.1 r hr hv
  have eq : j=k := ij.2.symm.trans ((congrArg scaleAt same).trans ik.2)
  subst k
  exact ⟨rfl,ra.trans vc.symm,tb.trans zd.symm⟩

/-- Every positive difference from these thirty rows avoids every earlier prefix gap. -/
theorem gap_not_forbidden {j a b : Nat} (jl : 42≤j) (jh : j<72)
    (ha : a∈points j) (hb : b∈points j) (hab : a<b) : b-a∉EarlyPrefix.forbidden := by
  obtain ⟨r,hr,t,ht,_,_,hpos,he⟩ := gap_data ha hb hab
  have ne : t≠r := by intro eq; subst t; omega
  intro hm
  exact (good jl jh).avoids t ht r hr ne (b-a) hm he.symm

end Erdos39.CyclicPoints
