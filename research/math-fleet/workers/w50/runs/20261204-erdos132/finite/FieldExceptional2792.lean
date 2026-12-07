import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
def reduction2792 : Certificate := {word:=10036416684104,scale:=12,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,4)]),(69284368,[(1,2)]),(70398480,[(1,-1)]),(87110160,[(1,-2)]),(86061584,[(1,-5)]),(88158736,[(1,8)]),(88224272,[(1,-2)]),(86069776,[(1,3)]),(88289808,[(1,1)]),(86065680,[(1,6)]),(87118608,[(1,-6)]),(70337040,[(1,4)])]}
theorem reduction2792_checked : checked 6 4 reduction2792=true := by decide +kernel
end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.reduction2792_checked
