import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block40 : W51.TriplePlanes.blocksOK 10 20 28 640 16=true := by decide +kernel

theorem late40 : W51.TripleLate.range 640 16=true := by decide +kernel

#print axioms late40
#print axioms block40
end W51.TripleCertificates
