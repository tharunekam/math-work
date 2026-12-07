import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block04 : W51.TriplePlanes.blocksOK 10 20 28 64 16=true := by decide +kernel

theorem late04 : W51.TripleLate.range 64 16=true := by decide +kernel

#print axioms late04
#print axioms block04
end W51.TripleCertificates
