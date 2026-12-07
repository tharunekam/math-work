import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block02 : W51.TriplePlanes.blocksOK 10 20 28 32 16=true := by decide +kernel

theorem late02 : W51.TripleLate.range 32 16=true := by decide +kernel

#print axioms late02
#print axioms block02
end W51.TripleCertificates
