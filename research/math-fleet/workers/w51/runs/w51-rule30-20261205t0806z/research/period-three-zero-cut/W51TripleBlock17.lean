import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block17 : W51.TriplePlanes.blocksOK 10 20 28 272 16=true := by decide +kernel

theorem late17 : W51.TripleLate.range 272 16=true := by decide +kernel

#print axioms late17
#print axioms block17
end W51.TripleCertificates
