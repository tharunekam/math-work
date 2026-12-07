import W51TripleLate

namespace W51.TripleCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block51 : W51.TriplePlanes.blocksOK 10 20 28 816 16=true := by decide +kernel

theorem late51 : W51.TripleLate.range 816 16=true := by decide +kernel

#print axioms late51
#print axioms block51
end W51.TripleCertificates
