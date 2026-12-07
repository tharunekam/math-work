# Every four-point set carries an arc

Assume an admissible E127/H3 template on twelve vertices with three disjoint holes. The isolated-pair packet proves that all outgoing rows have size at most five. The template has 90 forks. A supported vertex lies on exactly 22 forks, since 55-32-1=22.

Suppose a four-point set W has all six pairs blank. Its four triples contain exactly one designated hole. There must be a hole to avoid an ordinary tetrahedron, and disjointness allows at most one. Let that hole be A and let z be the fourth point. The three triples formed by z and a pair from A are ordinary.

Every vertex outside W must point to at least three vertices of W. If it points to z, it must point to at least one vertex of each pair of A, requiring two vertices of A. If it does not point to z, it must point to both vertices of every pair of A, requiring all three vertices of A. Otherwise one of the three ordinary triples extends to an ordinary tetrahedron.

The eight outside vertices therefore contribute at least 24 arcs into W. There are only 32 pairs across the partition, so the four outgoing row sizes in W sum to at most eight.

Four integers in the range zero through five with sum at most eight have total fork count at most thirteen. The eight outside rows contribute at most eighty forks. The global total ninety thus places the fork count inside W between ten and thirteen.

The fork deficit of the outside rows from eighty is consequently at most three. Every outside row whose size is smaller than five loses at least four forks. Hence all eight outside rows have size five, and the four rows inside W contribute exactly ten forks.

The only four-row degree patterns with the stated budget and ten forks have one row of size five and three rows of size zero or one. At least two of the three supported hole vertices in W have such a small row. For either vertex its centred fork count is zero. Its incoming vertices all lie outside W and have outgoing degree five, so its total incident fork count is a multiple of four. This contradicts the required value twenty-two.

Therefore every four-point set contains an arc. The assertion applies to the actual template. It uses no maximum-arc representative selection.

The included blank-four.js exhausts all 1296 bounded four-row degree tuples, checks the upper bound and equality patterns, and checks the outside fork loss and final congruence.
