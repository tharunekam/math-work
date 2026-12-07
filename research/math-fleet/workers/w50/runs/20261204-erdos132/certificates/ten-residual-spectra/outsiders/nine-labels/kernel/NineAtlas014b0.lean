import ResidualPageBindings

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos132.QuadraticPages.NineAtlas014b0
open Erdos132.QuadraticPages

def chart : RawChart := ⟨40111,3,93,14944,93,#[ (0,0),(1,0),(0,1),(30302,1),(1,30302),(15048,15048),(15048,12664),(12664,15048),(14991,12664),(12664,14991) ],#[ (14083,14083),(30038,35137),(35137,30038),(2591,12457),(12457,2591),(12457,12457),(27712,30038),(208,2591),(2591,208),(30038,27712),(27712,27712),(27448,25120),(25120,27448),(15255,27448),(27448,15255),(15255,15255) ],#[ [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[] ]⟩

def page0 : MeasuredPage := ⟨⟨0,[5,5,5,10,15,5,5,5],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,26167,6 ]⟩
def page1 : MeasuredPage := ⟨⟨0,[5,7,5,12,15,5,3,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,19047,34757,8013 ]⟩
def page2 : MeasuredPage := ⟨⟨0,[5,7,5,12,15,5,3,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,19047,34757,8013 ]⟩
def page3 : MeasuredPage := ⟨⟨0,[5,5,5,11,15,9,1,2,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,16365,5331,16302 ]⟩
def page4 : MeasuredPage := ⟨⟨0,[5,5,5,11,15,9,2,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,5331,16365,16302 ]⟩
def page5 : MeasuredPage := ⟨⟨0,[5,5,5,11,15,9,1,2,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,16365,5331,16302 ]⟩
def page6 : MeasuredPage := ⟨⟨0,[5,7,5,12,15,5,3,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,19047,34757,8013 ]⟩
def page7 : MeasuredPage := ⟨⟨0,[5,5,5,11,15,9,2,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,5331,16365,16302 ]⟩
def page8 : MeasuredPage := ⟨⟨0,[5,5,5,11,15,9,2,1,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,5331,16365,16302 ]⟩
def page9 : MeasuredPage := ⟨⟨0,[5,7,5,12,15,5,1,3,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,34757,19047,8013 ]⟩
def page10 : MeasuredPage := ⟨⟨0,[5,7,5,12,15,5,1,3,2],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,34757,19047,8013 ]⟩
def page11 : MeasuredPage := ⟨⟨0,[5,5,7,10,17,7,2,1,1],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,23869,13028,34840 ]⟩
def page12 : MeasuredPage := ⟨⟨0,[5,5,7,10,17,7,2,1,1],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,23869,13028,34840 ]⟩
def page13 : MeasuredPage := ⟨⟨0,[5,5,7,10,17,7,2,1,1],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,23869,13028,34840 ]⟩
def page14 : MeasuredPage := ⟨⟨0,[5,5,7,10,17,7,2,1,1],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,23869,13028,34840 ]⟩
def page15 : MeasuredPage := ⟨⟨0,[5,5,7,10,17,7,1,2,1],#[  ],#[  ]⟩,#[ 93,10409,5108,24062,18761,21380,13028,23869,34840 ]⟩

def book : Array MeasuredPage := #[ page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11,page12,page13,page14,page15 ]
theorem shape : chart.old.size=10 ∧ chart.extra.size=book.size ∧ chart.later.size=book.size := by decide +kernel

theorem checked0 : ((List.range 8).all (fun t=>
  let j:=t+0
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel
theorem checked8 : ((List.range 8).all (fun t=>
  let j:=t+8
  let p:=book[j]!
  chart.coversRow 9 j && p.boundTo chart j && p.page.checked 9 19 nineFloor))=true := by decide +kernel

#print axioms shape
#print axioms checked0
#print axioms checked8
end Erdos132.QuadraticPages.NineAtlas014b0
