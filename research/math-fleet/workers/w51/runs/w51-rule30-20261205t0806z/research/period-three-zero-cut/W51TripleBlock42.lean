import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block42 : W51.TriplePlanes.blocksOK 10 20 28 672 16=true := by decide +kernel

theorem late42 : W51.TripleLate.range 672 16=true := by decide +kernel

#print axioms late42
#print axioms block42
end W51.TripleCertificates
