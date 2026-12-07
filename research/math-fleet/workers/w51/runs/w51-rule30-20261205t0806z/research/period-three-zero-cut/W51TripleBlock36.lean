import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block36 : W51.TriplePlanes.blocksOK 10 20 28 576 16=true := by decide +kernel

theorem late36 : W51.TripleLate.range 576 16=true := by decide +kernel

#print axioms late36
#print axioms block36
end W51.TripleCertificates
