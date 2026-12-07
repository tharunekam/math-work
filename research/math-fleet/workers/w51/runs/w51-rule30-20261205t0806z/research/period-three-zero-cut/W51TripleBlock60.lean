import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block60 : W51.TriplePlanes.blocksOK 10 20 28 960 16=true := by decide +kernel

theorem late60 : W51.TripleLate.range 960 16=true := by decide +kernel

#print axioms late60
#print axioms block60
end W51.TripleCertificates
