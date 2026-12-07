import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw171 : Certificate := {word:=409772168,scale:=2,factors:=[(1,0),(0,4),(0,4)],terms:=[(69288464,[(1,-1)]),(69284368,[(1,1)]),(70337040,[(1,1)]),(70402832,[(1,1)]),(70402576,[(1,-1)])]}
theorem gram171 : checked 5 4 raw171=true := by decide +kernel
#print axioms gram171

def raw172 : Certificate := {word:=460103816,scale:=2,factors:=[(1,0),(2,0),(0,4)],terms:=[(70337040,[(1,-1)]),(70398480,[(1,1)]),(52507152,[(1,-1)]),(70332944,[(1,-1)]),(69284368,[(1,1)]),(70402832,[(1,-1)]),(70402576,[(1,1)]),(70402848,[(1,1)])]}
theorem gram172 : checked 5 4 raw172=true := by decide +kernel
#print axioms gram172

def raw176 : Certificate := {word:=172270216,scale:=1,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,-16)]),(52507152,[(1,16)]),(70398480,[(1,-16)]),(70337040,[(1,-5)]),(70332944,[(1,-2)]),(70337296,[(1,-7)])]}
theorem gram176 : checked 5 3 raw176=true := by decide +kernel
#print axioms gram176

def raw178 : Certificate := {word:=292070024,scale:=2,factors:=[(1,0),(0,4),(1,3)],terms:=[(69284368,[(1,1)]),(69288464,[(1,-1)]),(70402832,[(1,1)]),(70337040,[(1,1)]),(70402576,[(1,-1)])]}
theorem gram178 : checked 5 4 raw178=true := by decide +kernel
#print axioms gram178

def raw179 : Certificate := {word:=458007176,scale:=2,factors:=[(1,0),(3,0),(1,4)],terms:=[(70332944,[(1,-1)]),(69284368,[(1,3)]),(69288464,[(1,-2)]),(70402832,[(1,2)]),(70398480,[(1,2)]),(70337040,[(1,2)]),(70402576,[(1,-2)]),(52507152,[(1,-1)])]}
theorem gram179 : checked 5 4 raw179=true := by decide +kernel
#print axioms gram179

def raw180 : Certificate := {word:=460104328,scale:=-2,factors:=[(2,0),(3,0),(1,4)],terms:=[(70402832,[(1,-2)]),(70332944,[(1,2)]),(52507152,[(1,1)]),(69284368,[(1,-2)]),(70398480,[(1,-2)]),(70402576,[(1,2)]),(70337296,[(1,1)]),(70337040,[(1,-2)]),(69288464,[(1,1)])]}
theorem gram180 : checked 5 4 raw180=true := by decide +kernel
#print axioms gram180
end Erdos132.FieldTables.Exceptional
