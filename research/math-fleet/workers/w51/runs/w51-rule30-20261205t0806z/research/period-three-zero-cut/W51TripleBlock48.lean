import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block48 : W51.TriplePlanes.blocksOK 10 20 28 768 16=true := by decide +kernel

theorem late48 : W51.TripleLate.range 768 16=true := by decide +kernel

#print axioms late48
#print axioms block48
end W51.TripleCertificates
