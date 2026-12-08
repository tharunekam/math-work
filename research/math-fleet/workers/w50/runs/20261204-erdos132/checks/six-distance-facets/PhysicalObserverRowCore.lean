import PhysicalObserverSeedCore

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (PointBox stride metric cramer brackets)

structure Seed where
  indices : Triple
  colors : Triple
  common : Bool

structure Frame where
  points : List PointBox
  radii : List Box
  good : List Triple

def frame (M : Model) : Frame :=
  ⟨vertices.map (site M),hues.map (palette M) ++ [outerRadius M],triples.filter (usable M)⟩

def atPoint (F : Frame) (i : Nat) : PointBox := F.points.getD i (zero,zero)
def radius (F : Frame) (c : Nat) : Box := F.radii.getD c zero

def seedsFor (t : Triple) : List Seed :=
  ⟨t,(5,5,5),true⟩ ::
    hues.flatMap (fun a=>hues.flatMap (fun b=>hues.map (fun c=>⟨t,(a,b,c),false⟩)))

def seedPoint (F : Frame) (S : Seed) : PointBox :=
  let a:=atPoint F S.indices.1
  let b:=atPoint F S.indices.2.1
  let c:=atPoint F S.indices.2.2
  if S.common then cramer stride a b c zero zero zero else
    cramer stride a b c (radius F S.colors.1) (radius F S.colors.2.1) (radius F S.colors.2.2)

def fixed (S : Seed) (i c : Nat) : Bool :=
  if i=S.indices.1 then c==S.colors.1 else
  if i=S.indices.2.1 then c==S.colors.2.1 else
  if i=S.indices.2.2 then c==S.colors.2.2 else true

def options (F : Frame) (S : Seed) (ds : List Box) (i : Nat) : List Nat :=
  (List.range 6).filter (fun c=>fixed S i c && !disjoint (ds.getD i zero) (radius F c))

def pack (p color index : Nat) : Nat := p + (color <<< (3*index))
def spoke (p index : Nat) : Nat := (p >>> (3*index))%8

/-- All seven measured radii must agree with their prescribed hue. Every
occurrence of hue five additionally shares the same unknown diameter. -/
def traceRows (F : Frame) (S : Seed) (ds : List Box) (allowed : List Nat) :
    Nat → Nat → Nat → Nat → Box → Bool
  | 0, _, w, fresh, _ =>
    if S.common == decide (3≤fresh) then decide (w∈allowed) else true
  | n+1, i, w, fresh, diam =>
    (options F S ds i).all (fun c=>
      if c=5 then
        if disjoint diam (ds.getD i zero) then true
        else traceRows F S ds allowed n (i+1) (pack w c i) (fresh+1) (brackets diam (ds.getD i zero))
      else traceRows F S ds allowed n (i+1) (pack w c i) fresh diam)

def seedRows (F : Frame) (allowed : List Nat) (S : Seed) : Bool := Id.run do
  let p:=seedPoint F S
  if !(p.1.ok && p.2.ok) then return false
  let first:=metric stride p (atPoint F S.indices.1)
  if !first.ok then return false
  if disjoint first (radius F S.colors.1) then return true
  let ds:=vertices.map (fun i=>metric stride p (atPoint F i))
  if !(ds.all (fun b=>b.ok)) then return false
  return traceRows F S ds allowed 7 0 0 0 (radius F 5)

def rowCoverage (M : Model) (allowed : List Nat) : Bool :=
  let F:=frame M
  F.good.all (fun t=>(seedsFor t).all (seedRows F allowed))

end Erdos132.ObserverPatterns
