import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block13 : W51.TriplePlanes.blocksOK 10 20 28 208 16=true := by decide +kernel

theorem late13 : W51.TripleLate.range 208 16=true := by decide +kernel

#print axioms late13
#print axioms block13
end W51.TripleCertificates
