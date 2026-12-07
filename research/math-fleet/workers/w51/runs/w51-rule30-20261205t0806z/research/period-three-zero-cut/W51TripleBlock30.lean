import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block30 : W51.TriplePlanes.blocksOK 10 20 28 480 16=true := by decide +kernel

theorem late30 : W51.TripleLate.range 480 16=true := by decide +kernel

#print axioms late30
#print axioms block30
end W51.TripleCertificates
