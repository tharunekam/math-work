import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block55 : W51.TriplePlanes.blocksOK 10 20 28 880 16=true := by decide +kernel

theorem late55 : W51.TripleLate.range 880 16=true := by decide +kernel

#print axioms late55
#print axioms block55
end W51.TripleCertificates
