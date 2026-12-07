import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block31 : W51.TriplePlanes.blocksOK 10 20 28 496 16=true := by decide +kernel

theorem late31 : W51.TripleLate.range 496 16=true := by decide +kernel

#print axioms late31
#print axioms block31
end W51.TripleCertificates
