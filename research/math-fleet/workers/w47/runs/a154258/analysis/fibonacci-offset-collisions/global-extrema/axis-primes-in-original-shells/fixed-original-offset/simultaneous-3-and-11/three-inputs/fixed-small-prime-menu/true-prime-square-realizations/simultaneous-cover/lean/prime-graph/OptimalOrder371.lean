import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder365
import OptimalOrder366
import OptimalOrder370

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_469821393584167464179745253 : Nat.Prime 469821393584167464179745253 := by
  apply prime_from_factor_list (F:=469821393584167464179745252) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,24443,424967,3769136170878191] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_24443
    · exact prime_424967
    · exact prime_3769136170878191
  · exact power_one (lowBits 91 469821393584167464179745252) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 469821393584167464179745253, ((2 : ZMod 469821393584167464179745253)^(469821393584167464179745252/2)-1)*v=1 :=
      unit_check 469821393584167464179745253 2 (469821393584167464179745252/2) 234910696792083732089872626 (lowBits 91 (469821393584167464179745252/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 469821393584167464179745253, ((2 : ZMod 469821393584167464179745253)^(469821393584167464179745252/3)-1)*v=1 :=
      unit_check 469821393584167464179745253 2 (469821393584167464179745252/3) 467048968535442840992773635 (lowBits 91 (469821393584167464179745252/3)) (by decide +kernel) (by decide +kernel)
    have check_24443 : ∃ v : ZMod 469821393584167464179745253, ((2 : ZMod 469821393584167464179745253)^(469821393584167464179745252/24443)-1)*v=1 :=
      unit_check 469821393584167464179745253 2 (469821393584167464179745252/24443) 128193915249205057805854548 (lowBits 91 (469821393584167464179745252/24443)) (by decide +kernel) (by decide +kernel)
    have check_424967 : ∃ v : ZMod 469821393584167464179745253, ((2 : ZMod 469821393584167464179745253)^(469821393584167464179745252/424967)-1)*v=1 :=
      unit_check 469821393584167464179745253 2 (469821393584167464179745252/424967) 240648621414076399765666884 (lowBits 91 (469821393584167464179745252/424967)) (by decide +kernel) (by decide +kernel)
    have check_3769136170878191 : ∃ v : ZMod 469821393584167464179745253, ((2 : ZMod 469821393584167464179745253)^(469821393584167464179745252/3769136170878191)-1)*v=1 :=
      unit_check 469821393584167464179745253 2 (469821393584167464179745252/3769136170878191) 257478252614792128479140858 (lowBits 91 (469821393584167464179745252/3769136170878191)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_24443
    · exact check_424967
    · exact check_3769136170878191

#print axioms prime_469821393584167464179745253
end A154258.OptimalPrimeGraph
