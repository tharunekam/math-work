import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block21 : W51.TriplePlanes.blocksOK 10 20 28 336 16=true := by decide +kernel

theorem late21 : W51.TripleLate.range 336 16=true := by decide +kernel

#print axioms late21
#print axioms block21
end W51.TripleCertificates
