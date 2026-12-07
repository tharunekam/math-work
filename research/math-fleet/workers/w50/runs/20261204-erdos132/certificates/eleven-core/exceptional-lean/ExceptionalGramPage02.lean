import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw73 : Certificate := {word:=289965120,scale:=-4,factors:=[(0,0),(0,0),(0,0)],terms:=[(52507152,[(1,-7)]),(69284368,[(1,10)]),(70332944,[(1,-9)]),(69288464,[(1,-1)]),(70337040,[(1,9)])]}
theorem gram73 : checked 5 3 raw73=true := by decide +kernel
#print axioms gram73

def raw84 : Certificate := {word:=306254912,scale:=-6,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,4)]),(69284368,[(1,-14)]),(70398480,[(1,3)]),(70332944,[(1,5)]),(70337040,[(1,-2)]),(69288464,[(1,4)]),(70337296,[(1,-5)])]}
theorem gram84 : checked 5 3 raw84=true := by decide +kernel
#print axioms gram84

def raw87 : Certificate := {word:=289739840,scale:=2,factors:=[(0,0),(1,0),(1,0)],terms:=[(70332944,[(1,-2)]),(52507152,[(1,-3)]),(69288464,[(1,3)])]}
theorem gram87 : checked 5 3 raw87=true := by decide +kernel
#print axioms gram87

def raw90 : Certificate := {word:=306517056,scale:=12,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,57)]),(69284368,[(1,-45)]),(70332944,[(1,62)]),(70398480,[(1,-46)]),(70337040,[(1,-20)]),(70402576,[(1,40)]),(70337296,[(1,5)]),(70402832,[(1,-23)])]}
theorem gram90 : checked 5 3 raw90=true := by decide +kernel
#print axioms gram90

def raw92 : Certificate := {word:=38343744,scale:=54,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,-5)]),(69284368,[(1,-4)]),(70332944,[(1,-23)]),(69288464,[(1,9)]),(70337040,[(1,16)]),(70402832,[(1,-1)]),(70337296,[(1,1)])]}
theorem gram92 : checked 5 3 raw92=true := by decide +kernel
#print axioms gram92

def raw94 : Certificate := {word:=306779200,scale:=-6,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,10)]),(70332944,[(1,38)]),(69288464,[(1,-1)]),(70337040,[(1,-10)]),(69284368,[(1,-6)]),(70402832,[(1,-4)]),(70337296,[(1,4)])]}
theorem gram94 : checked 5 3 raw94=true := by decide +kernel
#print axioms gram94
end Erdos132.FieldTables.Exceptional
