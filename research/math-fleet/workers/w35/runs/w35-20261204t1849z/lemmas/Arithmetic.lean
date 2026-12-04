import Lean

namespace OMA.W35.Arithmetic

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem initial_7873 : (2 ^ (2 * 7873) + 1 : Nat) % 26384897608780675717 = 0 := by decide +kernel
theorem initial_8513 : (2 ^ (2 * 8513) + 1 : Nat) % 5634005557 = 0 := by decide +kernel
theorem initial_8761 : (2 ^ (2 * 8761) + 1 : Nat) % 724581098257 = 0 := by decide +kernel
theorem initial_9433 : (2 ^ (2 * 9433) + 1 : Nat) % 18790537 = 0 := by decide +kernel
theorem initial_9473 : (2 ^ (2 * 9473) + 1 : Nat) % 1482388249878475515955261 = 0 := by decide +kernel
theorem initial_9833 : (2 ^ (2 * 9833) + 1 : Nat) % 2715677941 = 0 := by decide +kernel
theorem c7873_13 : (26384897608780675718 : Nat) % 13 = 0 := by decide +kernel
theorem c7873_307 : (26384897608780675718 : Nat) % 307 = 0 := by decide +kernel
theorem c7873_13_to7 : (14 : Nat) % 7 = 0 := by decide +kernel
theorem c7873_307_to7 : (308 : Nat) % 7 = 0 := by decide +kernel
theorem c9473_square13 : (1482388249878475515955262 : Nat) % 169 = 0 := by decide +kernel
theorem c9833_s_to_u : (2715677942 : Nat) % 3107183 = 0 := by decide +kernel
theorem c9833_s_to19 : (2715677942 : Nat) % 19 = 0 := by decide +kernel
theorem c9833_u_to19 : (3107184 : Nat) % 19 = 0 := by decide +kernel

end OMA.W35.Arithmetic

#print axioms OMA.W35.Arithmetic.initial_7873
#print axioms OMA.W35.Arithmetic.initial_8513
#print axioms OMA.W35.Arithmetic.initial_8761
#print axioms OMA.W35.Arithmetic.initial_9433
#print axioms OMA.W35.Arithmetic.initial_9473
#print axioms OMA.W35.Arithmetic.initial_9833
#print axioms OMA.W35.Arithmetic.c7873_13
#print axioms OMA.W35.Arithmetic.c7873_307
#print axioms OMA.W35.Arithmetic.c7873_13_to7
#print axioms OMA.W35.Arithmetic.c7873_307_to7
#print axioms OMA.W35.Arithmetic.c9473_square13
#print axioms OMA.W35.Arithmetic.c9833_s_to_u
#print axioms OMA.W35.Arithmetic.c9833_s_to19
#print axioms OMA.W35.Arithmetic.c9833_u_to19
