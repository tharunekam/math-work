import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block18 : W51.TriplePlanes.blocksOK 10 20 28 288 16=true := by decide +kernel

theorem late18 : W51.TripleLate.range 288 16=true := by decide +kernel

#print axioms late18
#print axioms block18
end W51.TripleCertificates
