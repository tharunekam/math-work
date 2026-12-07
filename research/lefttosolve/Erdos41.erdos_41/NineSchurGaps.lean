module
prelude
public import ComplementaryGapSplit
public import SubdivisionTournament
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.NineSchurGaps
open ComplementaryGapSplit

private def Lift (P : Nat → Prop) (x : Int) : Prop := ∃ n : Nat, P n ∧ x = n

private theorem lifted {P : Nat → Prop} {n : Nat} (h : P n) : Lift P n := ⟨n,h,rfl⟩

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a,b,c], P x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private theorem member {P : Nat → Prop} (unique : ListTripleBridge.Unique P) :
    SubdivisionTournament.TripleMember (Lift P) := by
  rintro _ _ _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩ eq
  have perm : ([a,b,c] : List Nat).Perm [x,y,z] :=
    unique _ _ (support ha hb hc) (support hx hy hz) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hit := perm.mem_iff.mp (show a∈[a,b,c] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  omega

private theorem forbidden {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {a b c A B C : Nat} (ab : a<b) (bc : b<c) (AB : A<B) (BC : B<C)
    (first : P (a+A)) (second : P (b+B)) (third : P (c+C))
    (one : P (a+B) ∨ P (b+A)) (two : P (b+C) ∨ P (c+B))
    (long : P (a+C) ∨ P (c+A)) : False := by
  apply SubdivisionTournament.no_triangle (member unique)
      (a := (a:Int)) (b := (b:Int)) (c := (c:Int))
      (A := (A:Int)) (B := (B:Int)) (C := (C:Int))
      (by omega) (by omega) (by omega) (by omega)
  all_goals simp only [← Int.natCast_add]
  · exact lifted first
  · exact lifted second
  · exact lifted third
  · exact one.imp lifted lifted
  · exact two.imp lifted lifted
  · exact long.imp lifted lifted

/-- The whole target difference spectrum contains all three tested lengths. -/
def Hit (P : Nat → Prop) (u v d : Nat) : Prop :=
  Gap P (u*d) ∧ Gap P (v*d) ∧ Gap P ((u+v)*d)

private theorem ordered {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {x u v d e : Nat} (hu : 0<u) (hv : 0<v) (hd : 0<d) (he : 0<e)
    (left : P x) (mid : P (x+(u+v)*d)) (right : P (x+(u+v)*(d+e)))
    (first : Hit P u v d) (second : Hit P u v e) (both : Hit P u v (d+e)) : False := by
  have ud := Nat.mul_pos hu hd
  have vd := Nat.mul_pos hv hd
  have ue := Nat.mul_pos hu he
  have ve := Nat.mul_pos hv he
  have us := Nat.mul_pos hu (show 0<d+e by omega)
  have vs := Nat.mul_pos hv (show 0<d+e by omega)
  have h1 := (rational_grid unique x u v d ud vd left mid).mp ⟨first.1,first.2.1⟩
  have h2 := (rational_grid unique (x+(u+v)*d) u v e ue ve mid
    (by simpa only [Nat.mul_add,Nat.add_assoc] using right)).mp ⟨second.1,second.2.1⟩
  have h3 := (rational_grid unique x u v (d+e) us vs left right).mp ⟨both.1,both.2.1⟩
  simp only [Nat.add_mul,Nat.mul_add] at mid right h1 h2 h3
  apply forbidden unique (a:=x) (b:=x+u*d) (c:=x+u*d+u*e)
      (A:=0) (B:=v*d) (C:=v*d+v*e) (by omega) (by omega) (by omega) (by omega)
  · simpa using left
  · simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using mid
  · simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using right
  · rcases h1 with w | w
    · right; simpa using w
    · exact Or.inl w
  · rcases h2 with w | w
    · right; simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w
    · left; simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w
  · rcases h3 with w | w
    · right; simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w
    · left; simpa only [Nat.add_zero,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w

/-- The roots of any pair of complementary full-gap tests form a sum-free set. -/
theorem sum_free {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {u v d e : Nat} (hu : 0<u) (hv : 0<v) (hd : 0<d) (he : 0<e)
    (first : Hit P u v d) (second : Hit P u v e) (both : Hit P u v (d+e)) : False := by
  obtain ⟨x,left,right⟩ := both.2.2
  have uv : 0<u+v := by omega
  have hit := (iff_middle unique left
    (by simpa only [Nat.mul_add,Nat.add_assoc] using right)
    (Nat.mul_pos uv hd) (Nat.mul_pos uv he)).mp ⟨first.2.2,second.2.2⟩
  rcases hit with mid | mid
  · exact ordered unique hu hv hd he left mid right first second both
  · exact ordered unique hu hv he hd left mid
      (by simpa only [Nat.add_comm e d] using right) second first
      (by simpa only [Nat.add_comm e d] using both)

end Erdos41.NineSchurGaps

#print axioms Erdos41.NineSchurGaps.sum_free
