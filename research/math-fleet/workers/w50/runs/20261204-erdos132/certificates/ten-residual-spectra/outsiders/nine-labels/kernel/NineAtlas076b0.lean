import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas076b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40039,3,14641,27340,23822,#[ (0,0),(1,0),(0,1),(704,17263),(22073,17263),(32257,26299),(21523,26299),(22073,17966),(1,17966),(18267,3506) ],#[ (21523,17813),(704,17813) ],#[ [1],[] ]⟩

def page0 : MeasuredPage := ⟨⟨1,[9,9,9,9,9,10,0],#[ [4,3,2,2,1,0,1,3,0,5,4] ],#[ #[ 6 ] ]⟩,#[ 14641,23822,15858,19277,25205,12622,0 ]⟩
def page1 : MeasuredPage := ⟨⟨0,[9,9,9,9,9,10],#[  ],#[  ]⟩,#[ 14641,23822,15858,19277,25205,12622 ]⟩

def book : Array MeasuredPage := #[ page0,page1 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 2).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
end Erdos132.QuadraticPages.NineAtlas076b0
