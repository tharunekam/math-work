module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Lemmas
public import Init.Data.List.Sublist
public import Init.Data.Nat.Lemmas
@[expose] public section

namespace Erdos132.SignatureCliques
abbrev Tuple := List Nat
abbrev Bank := List (Tuple × List Nat)

def lookup (tail : Tuple) : Bank → List Nat
  | [] => []
  | (key,heads)::rest => if key=tail then heads else lookup tail rest

def member (bank : Bank) : Tuple → Bool
  | [] => false
  | x::xs => decide (x ∈ lookup xs bank)

def deletions : Tuple → List Tuple
  | [] => []
  | x::xs => xs :: (deletions xs).map (fun t => x::t)

def checkPair (old fresh : Bank) (tail : Tuple) (a b : Nat) : Bool :=
  if a<b then
    let child := b::a::tail
    member fresh child || (deletions child).any (fun q => !(member old q))
  else true

def checkGroup (old fresh : Bank) (row : Tuple × List Nat) : Bool :=
  row.2.all (fun a => row.2.all (fun b => checkPair old fresh row.1 a b))

private theorem lookup_source (old : Bank) (tail : Tuple) (x : Nat) (hx : x∈lookup tail old) :
    ∃ r ∈ old, r.1=tail ∧ r.2=lookup tail old := by
  induction old with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons row rest ih =>
    obtain ⟨key,heads⟩ := row
    if e : key=tail then
      exact ⟨(key,heads),List.mem_cons_self ..,e,by simp [lookup,e]⟩
    else
      have hr : x∈lookup tail rest := by simpa only [lookup,if_neg e] using hx
      obtain ⟨r,rr,rk,rh⟩ := ih hr
      exact ⟨r,List.mem_cons_of_mem _ rr,rk,by simpa only [lookup,if_neg e] using rh⟩

theorem accounted {old fresh : Bank} (h : old.all (checkGroup old fresh) = true)
    (tail : Tuple) (a b : Nat) (ab : a<b) (ha : member old (a::tail) = true)
    (hb : member old (b::tail) = true)
    (faces : ∀ q ∈ deletions (b::a::tail), member old q = true) :
    member fresh (b::a::tail) = true := by
  have aa : a∈lookup tail old := of_decide_eq_true ha
  have bb : b∈lookup tail old := of_decide_eq_true hb
  obtain ⟨r,hr,k,heads⟩ := lookup_source old tail a aa
  have hit := List.all_eq_true.mp h r hr
  have hs : a∈r.2 := heads ▸ aa
  have ht : b∈r.2 := heads ▸ bb
  have pair := List.all_eq_true.mp (List.all_eq_true.mp hit a hs) b ht
  rw [k] at pair
  change (if a<b then member fresh (b::a::tail) ||
    (deletions (b::a::tail)).any (fun q => !(member old q)) else true) = true at pair
  rw [if_pos ab] at pair
  rcases Bool.or_eq_true_iff.mp pair with done|bad
  · exact done
  · obtain ⟨q,hq,reject⟩ := List.any_eq_true.mp bad
    rw [faces q hq] at reject
    exact Bool.noConfusion reject

theorem deletion_info {xs q : Tuple} (hq : q ∈ deletions xs) :
    q.Sublist xs ∧ q.length+1=xs.length := by
  induction xs generalizing q with
  | nil => exact False.elim (List.not_mem_nil hq)
  | cons x xs ih =>
    change q ∈ xs :: (deletions xs).map (fun t => x::t) at hq
    rcases List.mem_cons.mp hq with first|later
    · subst q
      exact ⟨List.Sublist.cons x (List.Sublist.refl xs),rfl⟩
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp later
      subst q
      obtain ⟨sub,len⟩ := ih hp
      exact ⟨List.Sublist.cons_cons x sub,by simp only [List.length_cons]; omega⟩

def Supported (base : Bank) (s : Tuple) : Prop :=
  ∀ q : Tuple, q.Sublist s → q.length=5 → member base q=true

def Complete (n : Nat) (base stage : Bank) : Prop :=
  ∀ s : Tuple, s.length=n → s.Pairwise (·>·) → Supported base s → member stage s = true

theorem base_complete (base : Bank) : Complete 5 base base :=
  fun s size _ support => support s (List.Sublist.refl s) size

theorem advance {n : Nat} (size : 1≤n) (base old fresh : Bank) (prev : Complete n base old)
    (checked : old.all (checkGroup old fresh)=true) : Complete (n+1) base fresh := by
  intro s length descending support
  have validFace (q : Tuple) (hq : q ∈ deletions s) : member old q = true := by
    obtain ⟨sub,sz⟩ := deletion_info hq
    exact prev q (by omega) (descending.sublist sub)
      (fun r hr len => support r (hr.trans sub) len)
  cases s with
  | nil => simp only [List.length_nil] at length; omega
  | cons b s =>
    cases s with
    | nil => simp only [List.length_cons,List.length_nil] at length; omega
    | cons a tail =>
      have lt : a<b := (List.pairwise_cons.mp descending).1 a (List.mem_cons_self ..)
      have first : a::tail ∈ deletions (b::a::tail) := List.mem_cons_self ..
      have second : b::tail ∈ deletions (b::a::tail) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tail,List.mem_cons_self ..,rfl⟩)
      exact accounted checked tail a b lt (validFace _ first) (validFace _ second) validFace

end Erdos132.SignatureCliques
#print axioms Erdos132.SignatureCliques.accounted
#print axioms Erdos132.SignatureCliques.advance
