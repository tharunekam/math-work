import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block62 : W51.TriplePlanes.blocksOK 10 20 28 992 16=true := by decide +kernel

theorem late62 : W51.TripleLate.range 992 16=true := by decide +kernel

#print axioms late62
#print axioms block62
end W51.TripleCertificates
