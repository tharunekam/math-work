import APJoined
import OriginalBridge
import NegativeClause
import APAppend

namespace W117Centered256

def RedFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+2*d < N → f a = true → f (a+d) = true → f (a+2*d) = true → False

def BlueFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+16*d < N → ∃ j : Fin 17, f (a+j.val*d) = true

def forward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 256 then f (b+i) else false

def backward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 256 then f (b+(255-i)) else false

private theorem inside {i : Nat} {v : Bool} (h : (if i < 256 then v else false) = true) :
    i < 256 := by
  by_cases e : i < 256
  · exact e
  · simp [e] at h

theorem forward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 23) (hr : RedFree 279 f) :
    GreenAP256.NoTriple (forward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 256 := inside h2
  have ha : a < 256 := by omega
  have hmid : a+d < 256 := by omega
  apply hr (b+a) d hd (by omega)
  · simpa only [forward, if_pos ha] using h0
  · simpa only [forward, if_pos hmid, Nat.add_assoc] using h1
  · simpa only [forward, if_pos hlim, Nat.add_assoc] using h2

theorem backward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 23) (hr : RedFree 279 f) :
    GreenAP256.NoTriple (backward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 256 := inside h2
  have ha : a < 256 := by omega
  have hmid : a+d < 256 := by omega
  apply hr (b+(255-(a+2*d))) d hd (by omega)
  · simpa only [backward, if_pos hlim] using h2
  · rw [show b+(255-(a+2*d))+d = b+(255-(a+d)) by omega]
    simpa only [backward, if_pos hmid] using h1
  · rw [show b+(255-(a+2*d))+2*d = b+(255-a) by omega]
    simpa only [backward, if_pos ha] using h0

theorem forward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 23) (hp : BlueFree 279 f) :
    GreenAP256.HasEdges (forward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+a) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have jm : j.val*d ≤ 16*d := Nat.mul_le_mul_right d j16
  have hwin : a+j.val*d < 256 := by omega
  refine ⟨a+j.val*d, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_⟩
  simpa only [forward, if_pos hwin, Nat.add_assoc] using hj

theorem backward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 23) (hp : BlueFree 279 f) :
    GreenAP256.HasEdges (backward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+(255-(a+16*d))) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have t16 : 16-j.val ≤ 16 := by omega
  have th : 16-j.val < 17 := by omega
  have tm : (16-j.val)*d ≤ 16*d := Nat.mul_le_mul_right d t16
  have sum : (16-j.val)*d + j.val*d = 16*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel j16]
  have hwin : a+(16-j.val)*d < 256 := by omega
  refine ⟨a+(16-j.val)*d, List.mem_map.mpr ⟨16-j.val, List.mem_range.mpr th, rfl⟩, ?_⟩
  simp only [backward, if_pos hwin]
  rw [show b+(255-(a+(16-j.val)*d)) = b+(255-(a+16*d))+j.val*d by omega]
  exact hj

end W117Centered256

/-! Project every position of a checked AP-only eight point pattern onto the original counterexample CNF. -/
namespace W117Centered256
open Green17Bridge

private theorem insideSeed : ∀ x ∈ GreenAP256.seed, x < 256 := by
  intro x hx
  simp [GreenAP256.seed] at hx
  rcases hx with h|h|h|h|h|h|h|h <;> subst x <;> decide

private theorem extended_APs (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    RedFree 279 (GreenHitting.extend f) ∧ BlueFree 279 (GreenHitting.extend f) := by
  constructor
  · intro a d hd _ h1 h2 h3
    exact GreenHitting.noTriple_of_cnf hf a d hd h1 h2 h3
  · intro a d hd hlim
    by_cases hin : a+16*d < 278
    · obtain ⟨x,hx,hr⟩ := (GreenHitting.edges_of_cnf hf).long a d hd hin
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨j,List.mem_range.mp hj⟩,hr⟩
    · have he : a+16*d = 278 := by omega
      refine ⟨⟨16,by decide⟩,?_⟩
      change GreenHitting.extend f (a+16*d) = true
      simp [he, GreenHitting.extend]

private theorem projectOriginal {f : Nat → Bool} {cells : List Nat}
    (hl : ∀ x ∈ cells, x < 279)
    (he : ¬ ∀ x ∈ cells, GreenHitting.extend f x = true) :
    ¬ ∀ x ∈ cells.filter (fun n => decide (n<278)), f x = true := by
  intro hall
  apply he
  intro x hx
  by_cases h : x < 278
  · have hm : x ∈ cells.filter (fun n => decide (n<278)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true h⟩
    simp only [GreenHitting.extend, if_pos h]
    exact hall x hm
  · have hb := hl x hx
    have ht : x=278 := by omega
    simp [GreenHitting.extend,ht]

def forwardCells (b : Nat) := GreenAP256.seed.map (fun x => b+x)
def backwardCells (b : Nat) := GreenAP256.seed.map (fun x => b+(255-x))

private theorem forwardExcluded (b : Nat) (hb : b ≤ 23) (f : Nat → Bool)
    (hf : counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ (forwardCells b).filter (fun n => decide (n<278)), f x = true := by
  obtain ⟨hr,hp⟩ := extended_APs f hf
  apply projectOriginal
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := insideSeed x hx
    omega
  · intro hall
    apply GreenAP256.templateEight (forward_red hb hr) (forward_blue hb hp)
    intro x hx
    have h := hall (b+x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa only [forward, if_pos (insideSeed x hx)] using h

private theorem backwardExcluded (b : Nat) (hb : b ≤ 23) (f : Nat → Bool)
    (hf : counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ (backwardCells b).filter (fun n => decide (n<278)), f x = true := by
  obtain ⟨hr,hp⟩ := extended_APs f hf
  apply projectOriginal
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    omega
  · intro hall
    apply GreenAP256.templateEight (backward_red hb hr) (backward_blue hb hp)
    intro x hx
    have h := hall (b+(255-x)) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa only [backward, if_pos (insideSeed x hx)] using h

def row (cells : List Nat) : CNF.Clause Nat :=
  (cells.filter (fun n => decide (n<278))).map (fun x => (x,false))
def rows : List (CNF.Clause Nat) :=
  (List.range 24).flatMap (fun b => [row (forwardCells b), row (backwardCells b)])

theorem signed (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ r ∈ rows, CNF.Clause.eval f r = true := by
  intro r h
  obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp h
  have hl : b ≤ 23 := by have := List.mem_range.mp hb; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h|h
  · subst r
    exact W117Learned.negativeClause _ f (forwardExcluded b hl f hf)
  · subst r
    exact W117Learned.negativeClause _ f (backwardExcluded b hl f hf)

theorem append_eval (f : Nat → Bool) :
    (⟨counterexampleCNF.clauses ++ rows.toArray⟩ : CNF Nat).eval f = counterexampleCNF.eval f :=
  W117ClauseAppend.eval_of_sound counterexampleCNF rows f (fun hf => signed f hf)

theorem row_count : rows.length = 48 := by decide +kernel
end W117Centered256
#print axioms W117Centered256.signed
#print axioms W117Centered256.append_eval
#print axioms W117Centered256.row_count
