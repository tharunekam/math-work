import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block57 : W51.TriplePlanes.blocksOK 10 20 28 912 16=true := by decide +kernel

theorem late57 : W51.TripleLate.range 912 16=true := by decide +kernel

#print axioms late57
#print axioms block57
end W51.TripleCertificates
