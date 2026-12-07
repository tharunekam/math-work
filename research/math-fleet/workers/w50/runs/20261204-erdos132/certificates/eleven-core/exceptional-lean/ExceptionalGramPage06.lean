import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw136 : Certificate := {word:=304682056,scale:=-2,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,6)]),(70332944,[(1,-4)]),(52507152,[(1,-4)]),(70402576,[(1,-1)]),(70398480,[(1,3)])]}
theorem gram136 : checked 5 3 raw136=true := by decide +kernel
#print axioms gram136

def raw139 : Certificate := {word:=306779208,scale:=-2,factors:=[(0,0),(0,0),(2,0)],terms:=[(70332944,[(1,-2)]),(69284368,[(1,3)]),(52507152,[(1,-1)]),(70337040,[(1,1)]),(69288464,[(1,-1)])]}
theorem gram139 : checked 5 3 raw139=true := by decide +kernel
#print axioms gram139

def raw143 : Certificate := {word:=443126856,scale:=-2,factors:=[(0,0),(1,0),(3,0)],terms:=[(69288464,[(1,-1)]),(69284368,[(1,2)])]}
theorem gram143 : checked 5 4 raw143=true := by decide +kernel
#print axioms gram143

def raw146 : Certificate := {word:=155493448,scale:=-6,factors:=[(0,0),(0,0),(1,0)],terms:=[(69288464,[(1,16)]),(69284368,[(1,-4)]),(52507152,[(1,3)]),(70337040,[(1,4)]),(70332944,[(1,-2)]),(70402576,[(1,16)]),(70337296,[(1,-17)])]}
theorem gram146 : checked 5 3 raw146=true := by decide +kernel
#print axioms gram146

def raw147 : Certificate := {word:=157590600,scale:=96,factors:=[(1,0),(2,0),(1,3),(1,4)],terms:=[(70402576,[(3,32)]),(69288464,[(7,1)]),(70332944,[(3,-4)]),(69284368,[(3,3)]),(70332944,[(2,4)]),(69284368,[(2,-3)]),(70337040,[(3,-1)]),(69288464,[(3,6)]),(70337040,[(2,-7)]),(69288464,[(2,3)]),(69288464,[(5,-1)]),(69284368,[(5,4)]),(70337296,[(2,4)]),(70337296,[(3,-4)])]}
theorem gram147 : checked 5 4 raw147=true := by decide +kernel
#print axioms gram147

def raw149 : Certificate := {word:=304424008,scale:=2,factors:=[(0,0),(1,0),(1,0)],terms:=[(52507152,[(1,-1)]),(70337040,[(1,-2)]),(69288464,[(1,2)])]}
theorem gram149 : checked 5 3 raw149=true := by decide +kernel
#print axioms gram149
end Erdos132.FieldTables.Exceptional
