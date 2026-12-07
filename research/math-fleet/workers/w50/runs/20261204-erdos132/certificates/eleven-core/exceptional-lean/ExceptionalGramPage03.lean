import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw103 : Certificate := {word:=460104768,scale:=2,factors:=[(2,0),(3,0),(0,4)],terms:=[(70402832,[(1,1)]),(69284368,[(1,1)]),(70398480,[(1,1)]),(70332944,[(1,-1)]),(70337296,[(1,-1)]),(69288464,[(1,-1)]),(70337040,[(1,2)]),(70402576,[(1,-2)])]}
theorem gram103 : checked 5 4 raw103=true := by decide +kernel
#print axioms gram103

def raw104 : Certificate := {word:=306521152,scale:=-6,factors:=[(0,0),(0,0),(1,0)],terms:=[(70332944,[(1,8)]),(69288464,[(1,13)]),(70337040,[(1,-15)]),(52507152,[(1,-11)]),(69284368,[(1,-4)]),(70398480,[(1,-3)]),(70402576,[(1,4)]),(70337296,[(1,5)])]}
theorem gram104 : checked 5 3 raw104=true := by decide +kernel
#print axioms gram104

def raw105 : Certificate := {word:=537664,scale:=2,factors:=[(0,0),(0,3),(1,4)],terms:=[(70337040,[(1,-1)]),(70332944,[(1,1)]),(70402832,[(1,-1)]),(70402576,[(1,1)]),(70337296,[(1,1)])]}
theorem gram105 : checked 5 4 raw105=true := by decide +kernel
#print axioms gram105

def raw106 : Certificate := {word:=4731968,scale:=-2,factors:=[(0,3),(1,3),(1,4),(2,4)],terms:=[(70398480,[(5,2)]),(52507152,[(5,-1)]),(70337040,[(3,-1)]),(70332944,[(2,-1)]),(69284368,[(3,1)]),(69284368,[(5,-2)]),(69288464,[(2,-2)]),(69288464,[(5,2)]),(70337040,[(5,-2)]),(70337040,[(2,2)]),(70332944,[(7,1)]),(69288464,[(3,1)])]}
theorem gram106 : checked 5 4 raw106=true := by decide +kernel
#print axioms gram106

def raw109 : Certificate := {word:=443331648,scale:=-2,factors:=[(0,0),(1,0),(1,3)],terms:=[(52507152,[(1,-2)]),(69284368,[(1,-1)]),(70337040,[(1,1)]),(70332944,[(1,-2)]),(69288464,[(1,1)]),(70402576,[(1,2)]),(70402832,[(1,1)]),(70398480,[(1,-1)]),(70402848,[(1,1)])]}
theorem gram109 : checked 5 4 raw109=true := by decide +kernel
#print axioms gram109

def raw110 : Certificate := {word:=306263104,scale:=-2,factors:=[(1,0),(0,3),(0,4)],terms:=[(70402576,[(1,-1)]),(70402848,[(1,-1)]),(70337040,[(1,1)]),(70332944,[(1,-1)]),(70402832,[(1,1)]),(69284368,[(1,2)]),(52507152,[(1,-1)]),(70398480,[(1,2)])]}
theorem gram110 : checked 5 4 raw110=true := by decide +kernel
#print axioms gram110
end Erdos132.FieldTables.Exceptional
