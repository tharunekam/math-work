import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw160 : Certificate := {word:=443393096,scale:=2,factors:=[(3,0),(1,3),(1,4)],terms:=[(70398480,[(1,-1)]),(52507152,[(1,1)]),(70337040,[(1,-1)]),(70402832,[(1,-1)]),(70332944,[(1,1)])]}
theorem gram160 : checked 5 4 raw160=true := by decide +kernel
#print axioms gram160

def raw161 : Certificate := {word:=325952584,scale:=-2,factors:=[(0,0),(2,0),(0,3)],terms:=[(70337040,[(1,1)]),(69284368,[(1,1)]),(52507152,[(1,-1)]),(70337296,[(1,1)]),(70402832,[(1,-1)]),(70398480,[(1,-1)])]}
theorem gram161 : checked 5 4 raw161=true := by decide +kernel
#print axioms gram161

def raw162 : Certificate := {word:=323826760,scale:=2,factors:=[(3,0),(1,3),(1,3)],terms:=[(70398480,[(1,-1)]),(70332944,[(1,1)]),(52507152,[(1,1)]),(70402576,[(1,1)]),(70337040,[(1,-1)])]}
theorem gram162 : checked 5 4 raw162=true := by decide +kernel
#print axioms gram162

def raw163 : Certificate := {word:=438940744,scale:=2,factors:=[(0,0),(1,0),(1,0),(2,4)],terms:=[(52507152,[(5,-1)]),(69288464,[(3,1)])]}
theorem gram163 : checked 5 4 raw163=true := by decide +kernel
#print axioms gram163

def raw167 : Certificate := {word:=136618120,scale:=18,factors:=[(0,0),(0,0),(2,0)],terms:=[(70398480,[(1,-4)]),(52507152,[(1,1)]),(70332944,[(1,14)]),(69284368,[(1,14)]),(69288464,[(1,-14)]),(70402576,[(1,-3)]),(70337040,[(1,3)]),(70337296,[(1,23)]),(70402848,[(1,-6)])]}
theorem gram167 : checked 5 3 raw167=true := by decide +kernel
#print axioms gram167

def raw170 : Certificate := {word:=453812360,scale:=-4,factors:=[(0,0),(0,4),(0,4)],terms:=[(52507152,[(1,-1)]),(69284368,[(1,3)]),(70332944,[(1,-3)]),(70337296,[(1,-2)]),(70337040,[(1,4)]),(69288464,[(1,-2)]),(70402832,[(1,4)]),(70398480,[(1,2)]),(70402576,[(1,-4)])]}
theorem gram170 : checked 5 4 raw170=true := by decide +kernel
#print axioms gram170
end Erdos132.FieldTables.Exceptional
