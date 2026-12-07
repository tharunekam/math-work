import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas219b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40013,2,13,26114,25075,#[ (0,0),(1,0),(0,1),(6321,9923),(14451,1),(31932,24325),(6321,34041),(1,34596),(14451,9923),(30140,24325) ],#[ (27184,2471),(29791,34596),(30140,10222),(29791,10222) ],#[ [1,2,3],[2,3],[3],[] ]⟩

def page0 : MeasuredPage := ⟨⟨3,[7,7,7,8,8,8,10,0],#[ [0,3,2,1,0,2,4,1,5,5,6],[1,2,5,0,0,3,1,4,4,2,6],[2,1,0,4,5,2,1,3,0,3,6] ],#[ #[ 7,3,4 ],#[ 3,7,5 ],#[ 4,5,7 ] ]⟩,#[ 13,25075,20538,12873,6189,22906,6738,0 ]⟩
def page1 : MeasuredPage := ⟨⟨2,[9,9,9,9,9,10,0],#[ [1,2,5,0,0,3,1,4,4,2,3],[2,1,0,4,5,2,1,3,0,3,4] ],#[ #[ 6,5 ],#[ 5,6 ] ]⟩,#[ 13,25075,20538,12873,6189,22906,0 ]⟩
def page2 : MeasuredPage := ⟨⟨1,[9,9,9,9,10,9,0],#[ [2,1,0,4,5,2,1,3,0,3,5] ],#[ #[ 6 ] ]⟩,#[ 13,25075,20538,12873,6189,22906,0 ]⟩
def page3 : MeasuredPage := ⟨⟨0,[9,9,9,10,9,9],#[  ],#[  ]⟩,#[ 13,25075,20538,12873,6189,22906 ]⟩

def book : Array MeasuredPage := #[ page0,page1,page2,page3 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 4).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
end Erdos132.QuadraticPages.NineAtlas219b0
