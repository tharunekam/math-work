import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block05 : W51.TriplePlanes.blocksOK 10 20 28 80 16=true := by decide +kernel

theorem late05 : W51.TripleLate.range 80 16=true := by decide +kernel

#print axioms late05
#print axioms block05
end W51.TripleCertificates
