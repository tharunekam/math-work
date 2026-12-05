import SingleCaseReduction
import SingleRawCore

/-! Bind a finitely instantiated one-mismatch problem to the original 279-position red extension using only two fixed Boolean constants. -/
namespace Green17Mirror280.Single
open Green17Mirror280

def bits : List Nat → Nat
  | [] => 0
  | x :: tail => 2^x ||| bits tail

private theorem bit_iff (xs : List Nat) (j : Nat) : (bits xs).testBit j=true ↔ j∈xs := by
  induction xs with
  | nil => simp [bits]
  | cons a xs ih => simp [bits,Nat.testBit_or,Nat.testBit_two_pow,ih,eq_comm]

def blueList (h a d : Nat) : List Nat := ((List.range 17).map (fun j => representative (a+j*d))).filter (· != h)
def blueMask (h a d : Nat) := bits (blueList h a d)

private theorem mask_safe {f : Nat → Bool} {h a d : Nat}
    (blue : ∀ t : Fin 17, representative (a+t.val*d)≠h → f (representative (a+t.val*d))=false)
    {n : Nat} (on : (blueMask h a d).testBit n=true) : f n=false := by
  have member := (bit_iff (blueList h a d) n).mp on
  obtain ⟨hm,ne⟩ := List.mem_filter.mp member
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hm
  exact blue ⟨j,List.mem_range.mp jm⟩ (by simpa using ne)

private theorem good279 (f : Nat → Bool) (red : NoAP 279 2 f true) (blue : NoAP 279 16 f false) :
    all279.eval f=true := by
  have block (m : Nat) (p : Bool) (free : NoAP 279 m f (!p))
      {c : List (Nat × Bool)} (hc : c∈family279 m p) : c.any (fun l => f l.1==l.2)=true := by
    obtain ⟨k,_,row⟩ := List.mem_flatMap.mp hc
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp row
    have lim := List.mem_range.mp am
    obtain ⟨t,ht⟩ := Classical.not_forall.mp (free a (k+1) (by omega) (by omega))
    have hit : f (a+t.val*(k+1))=p := by cases p <;> cases e : f (a+t.val*(k+1)) <;> simp_all
    exact List.any_eq_true.mpr ⟨(_,p),List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩,by simp [hit]⟩
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hm
  change c ∈ (family279 2 false ++ family279 16 true).toArray at hm
  have h : c∈family279 2 false ++ family279 16 true := by simpa using hm
  rcases List.mem_append.mp h with l|r
  · exact block 2 false red l
  · exact block 16 true blue r

def assign (f : Nat → Bool) (v : Nat) := if v=139 then true else if v=140 then false else f v

private theorem rep_small (n : Nat) : representative n<139 := by
  unfold representative
  rcases Nat.le_total n (277-n) with le|le
  · rw [Nat.min_eq_left le];omega
  · rw [Nat.min_eq_right le];omega

private theorem roles (h mask : Nat) (left : Bool) (f : Nat → Bool)
    (fb : ∀ n, mask.testBit n=true → f n=false) :
    assign f ∘ role h mask left=caseColor h left f := by
  funext n
  have lt := rep_small n
  dsimp only [Function.comp_apply]
  by_cases he : n=278
  · simp only [role,caseColor,if_pos he]; rfl
  by_cases hl : n=h
  · simp only [role,caseColor,if_neg he,if_pos hl]
    cases left <;> rfl
  by_cases hr : n=277-h
  · simp only [role,caseColor,if_neg he,if_neg hl,if_pos hr]
    cases left <;> rfl
  simp only [role,caseColor,if_neg he,if_neg hl,if_neg hr]
  change assign f (if mask.testBit (representative n) then 140 else representative n) = f (representative n)
  by_cases mark : mask.testBit (representative n)=true
  · simp [role,caseColor,assign,he,hl,hr,mark,fb _ mark]
  · have q : mask.testBit (representative n)=false := Bool.eq_false_iff.mpr mark
    simp [role,caseColor,assign,he,hl,hr,q,show representative n≠139 by omega,
      show representative n≠140 by omega]

theorem excluded_of_source (h a d : Nat) (left : Bool) (hu : (source h (blueMask h a d) left).Unsat) :
    excludedCase h a d left := by
  intro f blue model
  have values := roles h (blueMask h a d) left f (fun _ hb => mask_safe blue hb)
  have base := good279 _ model.1 model.2
  have yes : (source h (blueMask h a d) left).eval (assign f)=true := by
    simp only [source,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,values,base]
    simp [Std.Sat.CNF.Clause.eval,assign]
  exact Bool.noConfusion ((hu _).symm.trans yes)

#print axioms excluded_of_source
end Green17Mirror280.Single
