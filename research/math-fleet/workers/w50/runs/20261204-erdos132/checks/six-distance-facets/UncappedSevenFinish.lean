module
prelude
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Data.List.Count
public import Init.Data.Bool
public import Init.Tactics
@[expose] public section
noncomputable section

namespace Erdos132.UncappedSevenFinish
structure Tail where
  site : Nat
  leftHue : Nat
  rightHue : Nat
  deriving DecidableEq, BEq
structure Group where
  first : Nat
  second : Nat
  edgeHue : Nat
  tails : List Tail
inductive Tree where
  | empty : Tree
  | node (g : Group) (left right : Tree) : Tree

def key (a b h : Nat) := (a*131072+b)*5+h
def Group.key (g : Group) := Erdos132.UncappedSevenFinish.key g.first g.second g.edgeHue
def lookup (k : Nat) : Tree → Option Group
  | .empty => none
  | .node g l r => if k=g.key then some g else if k<g.key then lookup k l else lookup k r
def agrees (g : Group) (a b h : Nat) :=
  decide (g.first=a ∧ g.second=b ∧ g.edgeHue=h)
def accepts (t : Tree) (a b h : Nat) (v : Tail) : Bool :=
  match lookup (key a b h) t with
  | none => false
  | some g => agrees g a b h && g.tails.any (fun x=>decide (x=v))
def rays (s : Nat) : List Nat := (List.range 7).map fun i=>s/5^i%5
def allHues (base : List Nat) (g : Group) (c d : Tail) (cd : Nat) :=
  base++rays g.first++rays g.second++rays c.site++rays d.site++
    [g.edgeHue,c.leftHue,d.leftHue,c.rightHue,d.rightHue,cd]
def twoRare (hues : List Nat) : Bool :=
  decide (2≤((List.range 5).filter (fun j=>decide (0<hues.count j ∧ hues.count j≤11))).length)
def rowOK (base : List Nat) (t : Tree) (g : Group) : Bool :=
  g.tails.all fun c=>g.tails.all fun d=>if c.site<d.site then
    (List.range 5).all fun cd=>
      !accepts t g.first c.site c.leftHue ⟨d.site,d.leftHue,cd⟩ ||
      (!accepts t g.second c.site c.rightHue ⟨d.site,d.rightHue,cd⟩ ||
        twoRare (allHues base g c d cd))
  else true
def graded (base : List Nat) (t : Tree) : Tree → Bool
  | .empty=>true
  | .node g l r=>rowOK base t g && (graded base t l && graded base t r)

theorem lookup_ok {base : List Nat} {t : Tree} (s : Tree) (k : Nat) {g : Group}
    (green : graded base t s=true) (found : lookup k s=some g) : rowOK base t g=true := by
  induction s with
  | empty => cases found
  | node par left right il ir =>
    obtain ⟨own,more⟩:=Bool.and_eq_true_iff.mp green
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp more
    unfold lookup at found
    split at found
    · cases found
      exact own
    · split at found
      · exact il l found
      · exact ir r found

theorem row_hues {base : List Nat} {t : Tree} {g : Group} {c d : Tail} {cd : Nat}
    (green : rowOK base t g=true) (hc : c∈g.tails) (hd : d∈g.tails)
    (inc : c.site<d.site) (small : cd<5)
    (left : accepts t g.first c.site c.leftHue ⟨d.site,d.leftHue,cd⟩=true)
    (right : accepts t g.second c.site c.rightHue ⟨d.site,d.rightHue,cd⟩=true) :
    twoRare (allHues base g c d cd)=true := by
  have a:=List.all_eq_true.mp green c hc
  have b:=List.all_eq_true.mp a d hd
  rw [if_pos inc] at b
  have out:=List.all_eq_true.mp b cd (List.mem_range.mpr small)
  simpa only [left,right,Bool.not_true,Bool.false_or] using out

theorem accept_mem {t : Tree} {a b h : Nat} {v : Tail} {g : Group}
    (found : lookup (key a b h) t=some g) (yes : accepts t a b h v=true) :
    g.first=a ∧ g.second=b ∧ g.edgeHue=h ∧ v∈g.tails := by
  simp only [accepts,found] at yes
  obtain ⟨same,seen⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨x,hx,raw⟩:=List.any_eq_true.mp seen
  obtain ⟨ha,hb,hh⟩:=of_decide_eq_true same
  exact ⟨ha,hb,hh,of_decide_eq_true raw ▸ hx⟩

theorem four_deletions {base : List Nat} {t : Tree} (green : graded base t t=true)
    (a b ab : Nat) (c d : Tail) (cd : Nat) (order : c.site<d.site) (small : cd<5)
    (abc : accepts t a b ab c=true) (abd : accepts t a b ab d=true)
    (acd : accepts t a c.site c.leftHue ⟨d.site,d.leftHue,cd⟩=true)
    (bcd : accepts t b c.site c.rightHue ⟨d.site,d.rightHue,cd⟩=true) :
    twoRare (allHues base ⟨a,b,ab,[]⟩ c d cd)=true := by
  cases found : lookup (key a b ab) t with
  | none => simp [accepts,found] at abc
  | some g =>
    obtain ⟨ha,hb,hh,hc⟩:=accept_mem found abc
    have hd:=(accept_mem found abd).2.2.2
    have row:=lookup_ok t (key a b ab) green found
    have left : accepts t g.first c.site c.leftHue ⟨d.site,d.leftHue,cd⟩=true := by simpa only [ha] using acd
    have right : accepts t g.second c.site c.rightHue ⟨d.site,d.rightHue,cd⟩=true := by simpa only [hb] using bcd
    have ok:=row_hues row hc hd order small left right
    simpa only [allHues,ha,hb,hh] using ok
end Erdos132.UncappedSevenFinish
#print axioms Erdos132.UncappedSevenFinish.four_deletions

end
