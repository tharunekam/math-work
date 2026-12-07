import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block24 : W51.TriplePlanes.blocksOK 10 20 28 384 16=true := by decide +kernel

theorem late24 : W51.TripleLate.range 384 16=true := by decide +kernel

#print axioms late24
#print axioms block24
end W51.TripleCertificates
