import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block27 : W51.TriplePlanes.blocksOK 10 20 28 432 16=true := by decide +kernel

theorem late27 : W51.TripleLate.range 432 16=true := by decide +kernel

#print axioms late27
#print axioms block27
end W51.TripleCertificates
