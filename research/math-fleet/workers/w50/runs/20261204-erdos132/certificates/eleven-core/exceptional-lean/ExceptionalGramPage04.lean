import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw113 : Certificate := {word:=306787392,scale:=1,factors:=[(1,0),(3,0),(0,4)],terms:=[(69284368,[(1,-1)]),(70332944,[(1,2)]),(52507152,[(1,1)]),(70337040,[(1,-1)])]}
theorem gram113 : checked 5 4 raw113=true := by decide +kernel
#print axioms gram113

def raw116 : Certificate := {word:=306779144,scale:=2,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,-5)]),(52507152,[(1,7)]),(70332944,[(1,2)]),(69288464,[(1,-2)]),(70337040,[(1,-3)]),(70402576,[(1,4)]),(70398480,[(1,-4)])]}
theorem gram116 : checked 5 3 raw116=true := by decide +kernel
#print axioms gram116

def raw117 : Certificate := {word:=459871240,scale:=-2,factors:=[(3,0),(3,0),(0,3)],terms:=[(70402832,[(1,-2)]),(69284368,[(1,-1)]),(70337296,[(1,1)]),(70337040,[(1,-2)]),(70402576,[(1,1)]),(70332944,[(1,1)]),(70398480,[(1,-1)]),(69288464,[(1,1)])]}
theorem gram117 : checked 5 4 raw117=true := by decide +kernel
#print axioms gram117

def raw118 : Certificate := {word:=325915656,scale:=-2,factors:=[(0,4),(0,4),(1,3)],terms:=[(69284368,[(1,1)]),(52507152,[(1,-2)]),(70332944,[(1,1)]),(70402832,[(1,-2)]),(70337296,[(1,1)]),(69288464,[(1,1)]),(70402576,[(1,-1)]),(70398480,[(1,1)])]}
theorem gram118 : checked 5 4 raw118=true := by decide +kernel
#print axioms gram118

def raw121 : Certificate := {word:=155488840,scale:=1,factors:=[(0,0),(0,0),(2,0)],terms:=[(69284368,[(1,-2)]),(70337040,[(1,-1)]),(69288464,[(1,1)])]}
theorem gram121 : checked 5 3 raw121=true := by decide +kernel
#print axioms gram121

def raw122 : Certificate := {word:=172266056,scale:=1,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,-3)]),(70337296,[(1,-2)]),(52507152,[(1,3)])]}
theorem gram122 : checked 5 3 raw122=true := by decide +kernel
#print axioms gram122
end Erdos132.FieldTables.Exceptional
