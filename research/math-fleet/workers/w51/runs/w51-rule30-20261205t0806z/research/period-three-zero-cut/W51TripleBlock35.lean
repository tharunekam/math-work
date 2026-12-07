import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block35 : W51.TriplePlanes.blocksOK 10 20 28 560 16=true := by decide +kernel

theorem late35 : W51.TripleLate.range 560 16=true := by decide +kernel

#print axioms late35
#print axioms block35
end W51.TripleCertificates
