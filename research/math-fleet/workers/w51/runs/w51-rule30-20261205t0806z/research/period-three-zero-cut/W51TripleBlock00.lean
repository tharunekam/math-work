import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block00 : W51.TriplePlanes.blocksOK 10 20 28 0 16=true := by decide +kernel

theorem late00 : W51.TripleLate.range 0 16=true := by decide +kernel

#print axioms late00
#print axioms block00
end W51.TripleCertificates
