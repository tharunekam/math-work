module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows43 : List Entry := [
  ⟨14836253,2,[2,2,557,6659]⟩,
  ⟨15027697,5,[2,2,2,2,3,3,79,1321]⟩,
  ⟨15657557,2,[2,2,709,5521]⟩,
  ⟨15990781,2,[2,2,3,5,13,13,19,83]⟩,
  ⟨16559381,2,[2,2,5,827969]⟩,
  ⟨16777183,3,[2,3,223,12539]⟩,
  ⟨16907767,3,[2,3,613,4597]⟩,
  ⟨17290813,2,[2,2,3,7,11,18713]⟩,
  ⟨17354941,2,[2,2,3,5,289249]⟩,
  ⟨17383687,3,[2,3,67,83,521]⟩,
  ⟨17472163,2,[2,3,1033,2819]⟩,
  ⟨18313951,6,[2,3,5,5,83,1471]⟩,
  ⟨18466303,3,[2,3,3077717]⟩,
  ⟨18824263,3,[2,3,1061,2957]⟩,
  ⟨18864121,17,[2,2,2,3,5,11,31,461]⟩,
  ⟨19633183,5,[2,3,3272197]⟩]

theorem good43 : rows43.all checks = true := by decide +kernel

#print axioms good43
end MathFleet.W406.LucasScalars
