import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block15 : W51.TriplePlanes.blocksOK 10 20 28 240 16=true := by decide +kernel

theorem late15 : W51.TripleLate.range 240 16=true := by decide +kernel

#print axioms late15
#print axioms block15
end W51.TripleCertificates
