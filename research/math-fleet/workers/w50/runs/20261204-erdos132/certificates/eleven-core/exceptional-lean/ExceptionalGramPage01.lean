import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw64 : Certificate := {word:=325886528,scale:=-2,factors:=[(2,0),(2,0),(0,2)],terms:=[(69284368,[(1,1)]),(70402832,[(1,-1)])]}
theorem gram64 : checked 5 4 raw64=true := by decide +kernel
#print axioms gram64

def raw66 : Certificate := {word:=155525696,scale:=6,factors:=[(0,0),(0,0),(2,0)],terms:=[(69288464,[(1,-3)]),(70332944,[(1,-14)]),(70402832,[(1,2)]),(70337296,[(1,-2)]),(70337040,[(1,10)])]}
theorem gram66 : checked 5 3 raw66=true := by decide +kernel
#print axioms gram66

def raw67 : Certificate := {word:=153690688,scale:=10,factors:=[(0,0),(0,0),(1,0)],terms:=[(70402832,[(1,-3)]),(70332944,[(1,9)]),(69284368,[(1,-9)]),(52507152,[(1,9)]),(70398480,[(1,3)]),(70402848,[(1,-2)])]}
theorem gram67 : checked 5 3 raw67=true := by decide +kernel
#print axioms gram67

def raw69 : Certificate := {word:=292364864,scale:=2,factors:=[(1,0),(0,2),(1,3)],terms:=[(69288464,[(1,-1)]),(52507152,[(1,-1)]),(69284368,[(1,-2)]),(70398480,[(1,1)]),(70402848,[(1,1)]),(70337040,[(1,-1)]),(70337296,[(1,1)]),(70402832,[(1,2)])]}
theorem gram69 : checked 5 4 raw69=true := by decide +kernel
#print axioms gram69

def raw70 : Certificate := {word:=325919296,scale:=-2,factors:=[(2,0),(2,0),(0,2)],terms:=[(70402832,[(1,-1)]),(69284368,[(1,1)])]}
theorem gram70 : checked 5 4 raw70=true := by decide +kernel
#print axioms gram70

def raw72 : Certificate := {word:=325952064,scale:=2,factors:=[(2,0),(2,0),(0,2)],terms:=[(52507152,[(1,1)]),(70337296,[(1,-1)])]}
theorem gram72 : checked 5 4 raw72=true := by decide +kernel
#print axioms gram72
end Erdos132.FieldTables.Exceptional
