import Mathlib.Tactic
import Std.Sat.CNF.Relabel
import Std.Tactic.BVDecide.LRAT.Checker

/-! A reflection-symmetric 278-site coloring cannot extend on the right whenever the pure 280-site palindromic progression formula is unsatisfiable. -/
namespace Green17Mirror280

def NoAP (n m : Nat) (r : Nat → Bool) (color : Bool) : Prop :=
  ∀ a d : Nat, 0<d → a+m*d<n → ¬∀ t : Fin (m+1), r (a+t.val*d)=color

def mirrorIndex (i : Nat) : Nat := if i<280 then min i (279-i) else i

def family (m : Nat) (pol : Bool) : List (List (Nat × Bool)) :=
  (List.range (279/m)).flatMap fun j =>
    (List.range (280-m*(j+1))).map fun a =>
      (List.range (m+1)).map fun t => (a+t*(j+1),pol)

def original : Std.Sat.CNF Nat := ⟨(family 2 false ++ family 16 true).toArray⟩
def reflected : Std.Sat.CNF Nat := original.relabel mirrorIndex
def selected (i : Fin 9) : Std.Sat.CNF Nat := reflected.add [(131+i.val,true)]
def cover : List (Nat × Bool) := (List.range 17).map fun t => (mirrorIndex (131+t),true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover_row : reflected.clauses[19591]? = some cover := by decide +kernel

private theorem cover_range : cover.all (fun l => decide (l.2=true ∧ 131≤l.1 ∧ l.1≤139))=true := by decide +kernel

theorem all_of_nine (h : ∀ i : Fin 9, (selected i).Unsat) : reflected.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hf
  have hc := (Array.all_eq_true_iff_forall_mem.mp hf) cover (Array.mem_of_getElem? cover_row)
  obtain ⟨l,lmem,bit⟩ := List.any_eq_true.mp hc
  have hr : l.2=true ∧ 131≤l.1 ∧ l.1≤139 := of_decide_eq_true (List.all_eq_true.mp cover_range l lmem)
  have eq : f l.1=true := (beq_iff_eq.mp bit).trans hr.1
  let i : Fin 9 := ⟨l.1-131,by omega⟩
  have ix : 131+i.val=l.1 := by dsimp [i];omega
  have holds : (selected i).eval f=true := by
    simp [selected,ix,eq,hf]
  exact Bool.noConfusion ((h i f).symm.trans holds)

private theorem family_sat (m : Nat) (p : Bool) (f : Nat → Bool)
    (h : NoAP 280 m f (!p)) {c : List (Nat × Bool)} (hc : c ∈ family m p) : c.any (fun l => f l.1 == l.2) = true := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  have fit := List.mem_range.mp ha
  obtain ⟨t,ht⟩ := Classical.not_forall.mp (h a (j+1) (by omega) (by omega))
  have hp : f (a+t.val*(j+1))=p := by cases p <;> cases hi : f (a+t.val*(j+1)) <;> simp_all
  apply List.any_eq_true.mpr
  exact ⟨(_,p),List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩,by simp [hp]⟩

private theorem no_palindrome (hu : reflected.Unsat) (f : Nat → Bool)
    (red : NoAP 280 2 f true) (blue : NoAP 280 16 f false)
    (sym : ∀ i, i<280 → f (279-i)=f i) : False := by
  have hc : f ∘ mirrorIndex = f := by
    funext i
    by_cases hi : i<280
    · by_cases lo : i≤279-i
      · simp [mirrorIndex,hi,Nat.min_eq_left lo]
      · simpa [mirrorIndex,hi,Nat.min_eq_right (by omega : 279-i≤i)] using sym i hi
    · simp [mirrorIndex,hi]
  have val : reflected.eval f=true := by
    rw [reflected,Std.Sat.CNF.eval_relabel,hc]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hm
    change c ∈ (family 2 false ++ family 16 true).toArray at hm
    have inList : c ∈ family 2 false ++ family 16 true := by simpa using hm
    rcases List.mem_append.mp inList with hr | hb
    · exact family_sat 2 false f red hr
    · exact family_sat 16 true f blue hb
  exact Bool.noConfusion ((hu f).symm.trans val)

def doubleEnd (h : Nat → Bool) (i : Nat) : Bool := if i=0 then h 278 else h (i-1)

private theorem double_symmetric (h : Nat → Bool) (s : ∀ i, i<278 → h (277-i)=h i)
    (i : Nat) (hi : i<280) : doubleEnd h (279-i)=doubleEnd h i := by
  by_cases z : i=0
  · subst i; rfl
  by_cases e : i=279
  · subst i; rfl
  have h' := s (i-1) (by omega)
  have he : 279-i-1=277-(i-1) := by omega
  simpa [doubleEnd,z,show 279-i≠0 by omega,he] using h'

private theorem double_safe (m : Nat) (f : Nat → Bool) (p : Bool)
    (nspan : ∀ d, m*d≠279) (sym : ∀ i, i<278 → f (277-i)=f i)
    (hf : NoAP 279 m f p) : NoAP 280 m (doubleEnd f) p := by
  have after (a d : Nat) (ha : 0<a) (hd : 0<d) (fit : a+m*d<280) :
      ¬∀ t : Fin (m+1), doubleEnd f (a+t.val*d)=p := by
    intro h
    apply hf (a-1) d hd (by omega)
    intro t
    have h' := h t
    simpa [doubleEnd,show a+t.val*d≠0 by omega,show a+t.val*d-1=a-1+t.val*d by omega] using h'
  intro a d hd fit h
  by_cases ha : 0<a
  · exact after a d ha hd fit h
  have az : a=0 := by omega
  subst a
  simp only [Nat.zero_add] at fit h
  let b := 279-m*d
  have ns := nspan d
  have bp : 0<b := by dsimp [b];omega
  apply after b d bp hd (by dsimp [b];omega)
  intro t
  let k : Fin (m+1) := ⟨m-t.val,by have := t.isLt;omega⟩
  have tbound : t.val*d≤m*d := Nat.mul_le_mul_right d (by have := t.isLt;omega)
  have kb : k.val*d=m*d-t.val*d := by simp [k,Nat.sub_mul]
  have ix : b+t.val*d=279-k.val*d := by dsimp [b];omega
  rw [ix,double_symmetric f sym (k.val*d) (by omega)]
  exact h k

theorem no_extension (hu : reflected.Unsat) (h : Nat → Bool)
    (s : ∀ i, i<278 → h (277-i)=h i)
    (red : NoAP 279 2 h true) (blue : NoAP 279 16 h false) : False :=
  no_palindrome hu (doubleEnd h) (double_safe 2 h true (by intro d;omega) s red)
    (double_safe 16 h false (by intro d;omega) s blue) (double_symmetric h s)

def extend (r : Nat → Bool) (last : Bool) (i : Nat) : Bool := if i=278 then last else r i

def Blocked (m : Nat) (r : Nat → Bool) (p : Bool) : Prop :=
  ∃ d : Nat, 0<d ∧ m*d≤278 ∧ ∀ t : Nat, t<m → r (278-(m-t)*d)=p

theorem extend_safe (m : Nat) (r : Nat → Bool) (p last : Bool)
    (free : NoAP 278 m r p) (safe : last≠p ∨ ¬Blocked m r p) : NoAP 279 m (extend r last) p := by
  intro a d dp fit h
  by_cases he : a+m*d=278
  · rcases safe with hl | nb
    · have hh := h (⟨m,by omega⟩ : Fin (m+1))
      change extend r last (a+m*d)=p at hh
      exact hl (by simpa [extend,he] using hh)
    · apply nb
      refine ⟨d,dp,by omega,?_⟩
      intro t ht
      have small := Nat.mul_lt_mul_of_pos_right ht dp
      have hh := h (⟨t,by omega⟩ : Fin (m+1))
      change extend r last (a+t*d)=p at hh
      have ix : 278-(m-t)*d=a+t*d := by rw [Nat.sub_mul];omega
      simpa [extend,show a+t*d≠278 by omega,ix] using hh
  · apply free a d dp (by omega)
    intro t
    have tbound : t.val*d≤m*d := Nat.mul_le_mul_right d (by have := t.isLt;omega)
    simpa [extend,show a+t.val*d≠278 by omega] using h t

theorem both_endpoints (hu : reflected.Unsat) (r : Nat → Bool)
    (s : ∀ i, i<278 → r (277-i)=r i) (red : NoAP 278 2 r true) (blue : NoAP 278 16 r false) :
    Blocked 2 r true ∧ Blocked 16 r false := by
  have sm (b : Bool) (i : Nat) (hi : i<278) : extend r b (277-i)=extend r b i := by
    simp [extend,show 277-i≠278 by omega,show i≠278 by omega,s i hi]
  constructor
  · by_contra nb
    exact no_extension hu (extend r true) (sm true)
      (extend_safe 2 r true true red (Or.inr nb))
      (extend_safe 16 r false true blue (Or.inl (by decide)))
  · by_contra nb
    exact no_extension hu (extend r false) (sm false)
      (extend_safe 2 r true false red (Or.inl (by decide)))
      (extend_safe 16 r false false blue (Or.inr nb))

#print axioms all_of_nine
#print axioms no_extension
#print axioms both_endpoints
end Green17Mirror280
