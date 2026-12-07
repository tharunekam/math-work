import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block20 : W51.TriplePlanes.blocksOK 10 20 28 320 16=true := by decide +kernel

theorem late20 : W51.TripleLate.range 320 16=true := by decide +kernel

#print axioms late20
#print axioms block20
end W51.TripleCertificates
