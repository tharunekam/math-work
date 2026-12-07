import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas025b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40013,2,3445,19674,3445,#[ (0,0),(1,0),(0,1),(8480,1),(21441,17260),(38572,17260),(17260,21441),(1921,21441),(38572,8480),(1,8480) ],#[ (1029,1029),(17260,38572),(21441,1921),(8480,38572) ],#[ [1,2,3],[2,3],[3],[] ]⟩

def page0 : MeasuredPage := ⟨⟨3,[7,7,7,7,8,9,10,0],#[ [3,5,2,1,0,2,3,1,0,4,6],[4,4,2,2,1,1,0,0,3,3,6],[5,3,1,2,2,0,1,3,4,0,6] ],#[ #[ 7,5,4 ],#[ 5,7,5 ],#[ 4,5,7 ] ]⟩,#[ 3445,7555,1629,38762,15947,1477,23761,0 ]⟩
def page1 : MeasuredPage := ⟨⟨2,[9,9,9,9,9,10,0],#[ [4,4,2,2,1,1,0,0,3,3,5],[5,3,1,2,2,0,1,3,4,0,4] ],#[ #[ 6,5 ],#[ 5,6 ] ]⟩,#[ 3445,7555,1629,38762,15947,1477,0 ]⟩
def page2 : MeasuredPage := ⟨⟨1,[9,9,9,9,10,9,0],#[ [5,3,1,2,2,0,1,3,4,0,5] ],#[ #[ 6 ] ]⟩,#[ 3445,7555,1629,38762,15947,1477,0 ]⟩
def page3 : MeasuredPage := ⟨⟨0,[9,9,9,9,9,10],#[  ],#[  ]⟩,#[ 3445,7555,1629,38762,15947,1477 ]⟩

def book : Array MeasuredPage := #[ page0,page1,page2,page3 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 4).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
end Erdos132.QuadraticPages.NineAtlas025b0
