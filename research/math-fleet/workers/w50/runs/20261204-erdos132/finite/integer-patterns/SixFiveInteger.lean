import IntegerGramCore

namespace Erdos132.ReflectedPattern.SixFiveInteger

set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option maxMemory 5000

def records : List Certificate := [
{word:=330183816,scale:=2,factors:=[(2,0),(3,0),(0,6),(1,5)],terms:=[(69288464,[(5,1)]),(70337296,[(7,-1)]),(70402848,[(7,-1)]),(70402849,[(5,1)])]},
{word:=598779528,scale:=4,factors:=[(1,0),(0,6),(3,5)],terms:=[(52507152,[(1,1)]),(69288464,[(1,-1)]),(70337296,[(1,1)]),(70402848,[(1,1)]),(70402849,[(1,-1)]),(70332944,[(1,2)]),(70398480,[(1,-2)])]},
{word:=464397960,scale:=2,factors:=[(2,0),(0,6),(1,5)],terms:=[(52507152,[(1,-1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
{word:=766387848,scale:=4,factors:=[(5,0),(0,4),(1,5)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,1)]),(70337296,[(1,-1)]),(70402848,[(1,-1)]),(70402849,[(1,1)]),(70332944,[(1,-2)]),(70398480,[(1,2)])]},
{word:=726484616,scale:=2,factors:=[(0,0),(1,0),(4,0),(5,0)],terms:=[(52507152,[(5,1),(13,-1)]),(69288464,[(5,1)]),(69284368,[(5,-2)])]}
]
theorem accepted : records.all (Erdos132.IntegerGram.checked 5 6) = true := by decide +kernel
theorem count : records.length = 5 := by decide +kernel

#print axioms accepted
#print axioms count
end Erdos132.ReflectedPattern.SixFiveInteger
