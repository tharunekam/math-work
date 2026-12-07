import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block11 : W51.TriplePlanes.blocksOK 10 20 28 176 16=true := by decide +kernel

theorem late11 : W51.TripleLate.range 176 16=true := by decide +kernel

#print axioms late11
#print axioms block11
end W51.TripleCertificates
