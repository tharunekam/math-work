import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block38 : W51.TriplePlanes.blocksOK 10 20 28 608 16=true := by decide +kernel

theorem late38 : W51.TripleLate.range 608 16=true := by decide +kernel

#print axioms late38
#print axioms block38
end W51.TripleCertificates
