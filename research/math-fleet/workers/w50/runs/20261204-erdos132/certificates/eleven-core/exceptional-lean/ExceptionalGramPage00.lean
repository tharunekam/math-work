import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw0 : Certificate := {word:=0,scale:=4,factors:=[(0,0),(0,0),(0,0)],terms:=[(52507152,[(1,1)])]}
theorem gram0 : checked 4 1 raw0=true := by decide +kernel
#print axioms gram0

def raw28 : Certificate := {word:=172560896,scale:=-3,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,-2)]),(70337040,[(1,2)]),(69284368,[(1,2)]),(70332944,[(1,2)]),(70402832,[(1,-1)]),(70337296,[(1,1)])]}
theorem gram28 : checked 5 3 raw28=true := by decide +kernel
#print axioms gram28

def raw32 : Certificate := {word:=4160,scale:=6,factors:=[(0,0),(0,0),(1,0)],terms:=[(69288464,[(1,1)]),(70337040,[(1,2)])]}
theorem gram32 : checked 5 2 raw32=true := by decide +kernel
#print axioms gram32

def raw40 : Certificate := {word:=460169280,scale:=2,factors:=[(1,0),(2,0),(2,0)],terms:=[(52507152,[(1,-1)]),(70402832,[(1,-2)]),(70337296,[(1,2)])]}
theorem gram40 : checked 5 4 raw40=true := by decide +kernel
#print axioms gram40

def raw47 : Certificate := {word:=153358912,scale:=-4,factors:=[(0,0),(0,0),(0,0)],terms:=[(52507152,[(1,5)]),(69284368,[(1,10)]),(69288464,[(1,-10)]),(70402576,[(1,-6)])]}
theorem gram47 : checked 5 2 raw47=true := by decide +kernel
#print axioms gram47

def raw60 : Certificate := {word:=306487872,scale:=6,factors:=[(0,0),(0,0),(2,0)],terms:=[(70337296,[(1,-1)]),(70332944,[(1,-2)]),(69284368,[(1,-6)]),(52507152,[(1,6)]),(70402832,[(1,-2)]),(70398480,[(1,-8)])]}
theorem gram60 : checked 5 3 raw60=true := by decide +kernel
#print axioms gram60
end Erdos132.FieldTables.Exceptional
