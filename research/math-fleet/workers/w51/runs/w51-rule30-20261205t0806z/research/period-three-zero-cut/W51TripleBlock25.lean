import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block25 : W51.TriplePlanes.blocksOK 10 20 28 400 16=true := by decide +kernel

theorem late25 : W51.TripleLate.range 400 16=true := by decide +kernel

#print axioms late25
#print axioms block25
end W51.TripleCertificates
