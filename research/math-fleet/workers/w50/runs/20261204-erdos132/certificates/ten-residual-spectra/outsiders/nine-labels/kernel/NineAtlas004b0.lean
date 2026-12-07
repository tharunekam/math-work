import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas004b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40039,3,122,9650,122,#[ (0,0),(1,0),(0,1),(1,22816),(22816,1),(37253,37253),(22129,37253),(37253,22129),(24171,22129),(22129,24171) ],#[ (28587,28587),(17911,15868),(15868,17911),(25603,25603),(25603,17911),(17911,25603) ],#[ [],[],[],[],[],[] ]⟩

def page0 : MeasuredPage := ⟨⟨0,[5,10,10,10,5,5,5,5],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,4221,24325 ]⟩
def page1 : MeasuredPage := ⟨⟨0,[5,10,12,12,5,6,2,2,1],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,9705,32788,12620 ]⟩
def page2 : MeasuredPage := ⟨⟨0,[5,10,12,12,5,6,2,2,1],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,9705,32788,12620 ]⟩
def page3 : MeasuredPage := ⟨⟨0,[5,10,12,12,5,6,2,1,2],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,9705,12620,32788 ]⟩
def page4 : MeasuredPage := ⟨⟨0,[5,10,12,12,5,6,2,2,1],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,9705,32788,12620 ]⟩
def page5 : MeasuredPage := ⟨⟨0,[5,10,12,12,5,6,2,2,1],#[  ],#[  ]⟩,#[ 122,20983,17649,23205,14315,27232,9705,32788,12620 ]⟩

def book : Array MeasuredPage := #[ page0,page1,page2,page3,page4,page5 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 6).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
end Erdos132.QuadraticPages.NineAtlas004b0
