import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas066b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40013,2,3445,21729,15947,#[ (0,0),(1,0),(0,1),(1,24673),(15340,24673),(23820,854),(15340,854),(938,15256),(23820,15256),(30729,9789) ],#[ (20767,38493),(938,39580),(39509,9789),(39509,39580) ],#[ [1,2,3],[2,3],[3],[] ]⟩

def page0 : MeasuredPage := ⟨⟨3,[8,8,8,7,7,7,10,0],#[ [3,5,4,2,5,4,0,3,1,0,6],[4,5,5,3,4,3,2,2,0,1,6],[5,3,4,5,2,0,4,1,3,1,6] ],#[ #[ 7,1,2 ],#[ 1,7,0 ],#[ 2,0,7 ] ]⟩,#[ 3445,15947,1629,7555,38762,1477,23761,0 ]⟩
def page1 : MeasuredPage := ⟨⟨2,[10,9,9,9,9,9,0],#[ [4,5,5,3,4,3,2,2,0,1,1],[5,3,4,5,2,0,4,1,3,1,2] ],#[ #[ 6,0 ],#[ 0,6 ] ]⟩,#[ 3445,15947,1629,7555,38762,1477,0 ]⟩
def page2 : MeasuredPage := ⟨⟨1,[9,9,10,9,9,9,0],#[ [5,3,4,5,2,0,4,1,3,1,0] ],#[ #[ 6 ] ]⟩,#[ 3445,15947,1629,7555,38762,1477,0 ]⟩
def page3 : MeasuredPage := ⟨⟨0,[9,10,9,9,9,9],#[  ],#[  ]⟩,#[ 3445,15947,1629,7555,38762,1477 ]⟩

def book : Array MeasuredPage := #[ page0,page1,page2,page3 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 4).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
end Erdos132.QuadraticPages.NineAtlas066b0
