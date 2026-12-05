import PrimeFiber

/-! Enlarge a prime polarity graph by giving each selected fiber class a new
vertex adjacent to all members of that class. Edges on an old class include
the non-loop edges that satisfy the original polarity equation. -/
namespace Ramsey552.ApexAmbient
open EdgePentagons PrimeFiber

private theorem congr_index {p t : Nat} {x y : Fin t} (region : t≤p)
    (d : (p:Int)∣(x.val:Int)-y.val) : x=y := by
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  rw [Int.emod_eq_of_lt (by omega) (by have := x.isLt;omega),
      Int.emod_eq_of_lt (by omega) (by have := y.isLt;omega)] at e
  exact Fin.ext (by omega)

/-- Common neighbors are unique even when old edges use a repeated class. -/
theorem block_unique {t p : Nat} (region : t≤p) (prime : PrimeRuler.PrimeDivisor p)
    {u v a b : Vertex t p} (different : u≠v)
    (ua : Block u a) (va : Block v a) (ub : Block u b) (vb : Block v b) : a=b := by
  have cross : (p:Int) ∣ ((u.1.val:Int)-v.1.val)*((a.1.val:Int)-b.1.val) := by
    obtain ⟨m,hm⟩ := ua;obtain ⟨n,hn⟩ := va
    obtain ⟨q,hq⟩ := ub;obtain ⟨s,hs⟩ := vb
    refine ⟨-m+n+q-s,?_⟩
    calc
      _ = -((u.2.val:Int)+a.2.val-u.1.val*(a.1.val:Int))+
            (v.2.val+a.2.val-v.1.val*(a.1.val:Int))+
            (u.2.val+b.2.val-u.1.val*(b.1.val:Int))-
            (v.2.val+b.2.val-v.1.val*(b.1.val:Int)) := by
              grind
      _ = _ := by rw [hm,hn,hq,hs];grind
  rcases prime _ _ cross with left|right
  · exact (different (one_in_class (congr_index region left) ua va)).elim
  · exact one_in_class (congr_index region right) (symmetric ua) (symmetric ub)

def Adj {t p : Nat} {J : Type} (label : J→Fin t) :
    Sum (Vertex t p) J → Sum (Vertex t p) J → Prop
  | .inl x,.inl y => x≠y ∧ Block x y
  | .inl x,.inr j => x.1=label j
  | .inr j,.inl x => x.1=label j
  | .inr _,.inr _ => False

def graph {t p : Nat} {J : Type} (label : J→Fin t) (inject : ∀ i j,label i=label j→i=j)
    (region : t≤p) (prime : PrimeRuler.PrimeDivisor p) : Graph (Sum (Vertex t p) J) where
  adj := Adj label
  symm := by
    intro x y h;cases x <;> cases y <;> simp only [Adj] at *
    · exact ⟨Ne.symm h.1,symmetric h.2⟩
    all_goals exact h
  loopless := by
    intro x h;cases x with
    | inl x => exact h.1 rfl
    | inr _ => exact h
  unique := by
    intro x y a b ne xa ya xb yb
    cases x <;> cases y <;> cases a <;> cases b <;> simp only [Adj] at xa ya xb yb
    all_goals first | contradiction | skip
    · apply congrArg Sum.inl; exact block_unique region prime (fun e=>ne (congrArg Sum.inl e)) xa.2 ya.2 xb.2 yb.2
    · exact (ne (congrArg Sum.inl (one_in_class (xb.trans yb.symm) xa.2 ya.2))).elim
    · exact (ne (congrArg Sum.inl (one_in_class (xa.trans ya.symm) xb.2 yb.2))).elim
    · exact congrArg Sum.inr (inject _ _ (xa.symm.trans xb))
    · exact congrArg Sum.inl (one_in_class (ya.trans yb.symm) (symmetric xa.2) (symmetric xb.2))
    · exact congrArg Sum.inl (one_in_class (xa.trans xb.symm) (symmetric ya.2) (symmetric yb.2))
    · exact (ne (congrArg Sum.inr (inject _ _ (xa.symm.trans ya)))).elim

#print axioms block_unique
#print axioms graph
end Ramsey552.ApexAmbient
