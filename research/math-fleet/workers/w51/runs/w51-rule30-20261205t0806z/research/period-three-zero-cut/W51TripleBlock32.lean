import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block32 : W51.TriplePlanes.blocksOK 10 20 28 512 16=true := by decide +kernel

theorem late32 : W51.TripleLate.range 512 16=true := by decide +kernel

#print axioms late32
#print axioms block32
end W51.TripleCertificates
