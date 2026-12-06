import CertifiedIntervals
import FormalConjectures.ErdosProblems.«30»

namespace W866.SidonCrops

theorem shifted_sidon_bound (N : ℕ) (hl : 97158 ≤ N) (hh : N ≤ 262357) :
    (N+811).sqrt+1 ≤ Erdos30.h N := strengthened N hl hh

theorem continued_sidon_bound (N : ℕ) (hl : 97964 ≤ N) (hh : N ≤ 263163) :
    (N+5).sqrt+1 ≤ Erdos30.h N := continuation N hl hh

end W866.SidonCrops

#print axioms W866.SidonCrops.checks_sound
#print axioms W866.SidonCrops.all_sizes
#print axioms W866.SidonCrops.shifted_sidon_bound
#print axioms W866.SidonCrops.continued_sidon_bound
