module
prelude
public import FourCoefficient
public section

namespace Erdos132.FieldSpoke
open Erdos132.FourCoefficient

abbrev Triple := Nat × Nat × Nat

structure RadiusGroup where
  words : List Nat
  numerator : V
  denominator : V

structure Model where
  n : Nat
  word : Nat
  m : Modulus
  palette : List V
  old : List Triple
  groups : List RadiusGroup

@[expose] def zero : V := constant 0
@[expose] def edge (r : Model) (i j : Nat) : V :=
  if i=j then zero else
    let a := min i j
    let b := max i j
    let k := a*(2*r.n-a-1)/2+(b-a-1)
    r.palette.getD ((r.word / 8^k) % 8) zero

structure Frame where
  A : V
  C : V
  T : V
  G : V
  radii : List V
  basis : List (V × V × V)

@[expose] def frame (r : Model) (a b c : Nat) : Frame :=
  let product := mul r.m
  let A := edge r a b
  let C := edge r a c
  let T := sub (add A C) (edge r b c)
  let G := sub (scale 4 (product A C)) (product T T)
  let basis := (List.range r.n).map fun i =>
    let y := edge r a i
    (product G y,sub (add A y) (edge r b i),sub (add C y) (edge r c i))
  ⟨A,C,T,G,r.palette.map (product G),basis⟩

inductive Result where
  | badRadius
  | coincident
  | severalNew
  | onlyOld
  | star (word : Nat) (numerator : V)

@[expose] def encode (colours : List Nat) : Nat := colours.foldr (fun c w => c+8*w) 0

@[expose] def labels (radii values : List V) : List Nat :=
  values.map fun v => radii.findIdx (fun p => decide (p=v))

@[expose] def identify (radii values : List V) : Result :=
  if values.any (fun v => decide (v=zero)) then .coincident else
    match values.filter (fun v => !(radii.any fun p => decide (p=v))) with
    | [] => .onlyOld
    | z::zs =>
      if zs.all (fun v => decide (v=z)) then .star (encode (labels radii values)) z else .severalNew

@[expose] def radiusNumerator (r : Model) (f : Frame) (U V' : V) : V :=
  let product := mul r.m
  add (sub (product f.C (product U U)) (product f.T (product U V'))) (product f.A (product V' V'))

@[expose] def numerators (r : Model) (f : Frame) (U V' S : V) : List V :=
  let product := mul r.m
  let alpha := sub (scale 2 (product f.C U)) (product f.T V')
  let beta := sub (scale 2 (product f.A V')) (product f.T U)
  f.basis.map fun (Y,W,Z) => sub (sub (add S Y) (product alpha W)) (product beta Z)

@[expose] def classify (r : Model) (f : Frame) (U V' : V) (oldRadius : Option Nat) : Result :=
  let S := radiusNumerator r f U V'
  if oldRadius.any (fun i => decide (S≠f.radii.getD i zero)) then .badRadius else
    identify f.radii (numerators r f U V' S)

@[expose] def groupMatches (r : Model) (g : RadiusGroup) (word : Nat) (num den : V) : Bool :=
  g.words.contains word && decide (mul r.m g.denominator num=mul r.m den g.numerator)

@[expose] def accepts (r : Model) (G : V) : Result → Bool
  | .star word num => r.groups.any (fun g => groupMatches r g word num G)
  | _ => true

@[expose] def oldTrial (r : Model) (f : Frame) (i j k : Nat) : Result :=
  let p := r.palette.getD i zero
  classify r f (add f.A (sub p (r.palette.getD j zero)))
    (add f.C (sub p (r.palette.getD k zero))) (some i)

@[expose] def checkAnchor (r : Model) (a b c : Nat) : Bool :=
  let f := frame r a b c
  decide (f.G=zero) ||
    (accepts r f.G (classify r f f.A f.C none) &&
      (!(r.old.contains (a,b,c)) || (List.range 4).all (fun i =>
        (List.range 4).all (fun j => (List.range 4).all (fun k =>
          accepts r f.G (oldTrial r f i j k))))))

@[expose] def separated (r : Model) : List RadiusGroup → Bool
  | [] => true
  | g::gs => decide (g.denominator≠zero) &&
    gs.all (fun h => decide (mul r.m g.numerator h.denominator ≠
      mul r.m h.numerator g.denominator)) && separated r gs

@[expose] def Model.check (r : Model) : Bool :=
  decide (r.palette.length=4) && separated r r.groups &&
    (List.range r.n).all (fun a => (List.range r.n).all (fun b =>
      (List.range r.n).all (fun c => decide (¬(a<b ∧ b<c)) || checkAnchor r a b c)))

theorem group_of_star {r : Model} {den num : V} {word : Nat}
    (verified : accepts r den (.star word num)=true) :
    ∃ g∈r.groups, word∈g.words ∧ mul r.m g.denominator num=mul r.m den g.numerator := by
  obtain ⟨g,hg,h⟩ := List.any_eq_true.mp verified
  exact ⟨g,hg,by simpa [groupMatches] using h⟩

end Erdos132.FieldSpoke
#print axioms Erdos132.FieldSpoke.group_of_star
