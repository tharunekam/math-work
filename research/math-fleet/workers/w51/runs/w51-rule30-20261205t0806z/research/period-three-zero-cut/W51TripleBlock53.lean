import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block53 : W51.TriplePlanes.blocksOK 10 20 28 848 16=true := by decide +kernel

theorem late53 : W51.TripleLate.range 848 16=true := by decide +kernel

#print axioms late53
#print axioms block53
end W51.TripleCertificates
