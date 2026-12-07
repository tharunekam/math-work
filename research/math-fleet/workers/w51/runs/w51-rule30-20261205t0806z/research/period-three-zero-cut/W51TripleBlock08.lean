import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block08 : W51.TriplePlanes.blocksOK 10 20 28 128 16=true := by decide +kernel

theorem late08 : W51.TripleLate.range 128 16=true := by decide +kernel

#print axioms late08
#print axioms block08
end W51.TripleCertificates
