import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block07 : W51.TriplePlanes.blocksOK 10 20 28 112 16=true := by decide +kernel

theorem late07 : W51.TripleLate.range 112 16=true := by decide +kernel

#print axioms late07
#print axioms block07
end W51.TripleCertificates
