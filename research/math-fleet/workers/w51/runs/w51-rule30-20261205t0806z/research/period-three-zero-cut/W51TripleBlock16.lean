import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block16 : W51.TriplePlanes.blocksOK 10 20 28 256 16=true := by decide +kernel

theorem late16 : W51.TripleLate.range 256 16=true := by decide +kernel

#print axioms late16
#print axioms block16
end W51.TripleCertificates
