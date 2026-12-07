# Moving three donor labels still cannot complete the square

The same two donor frames require at least **four** of their 47 uniquely represented labels to move, even with all five repeats and all 17 initially absent labels placed freely. The check covers all 16,215 ways to release three distinct labels. It supplements the zero-, one-, and two-release proof in this directory.

In 11,884 cases, no disjoint assignment of labels fills the enclosed rectangular holes. In another 4,283 cases an area inequality eliminates all 4,542 surviving assignments. The checker pads both ends of each donor frame and considers the smallest still-available tile classed as large. Every larger oblong contains a translate of that oblong, in one orientation, through any given unit cell it covers. The checker enumerates the unobstructed rectangles between obstacle coordinates, including those extending into the padding. The area which no large tile can reach exceeds the combined area of the smaller available tiles. Padding relaxes the conditions on the other donor frame and the outside boundary.

The remaining 48 cases produce 50 chamber certificates. The independent rightmost search visits 35,740 nodes and rejects every covering. The companion program independently reconstructs the geometric area cuts using a coordinate-compressed row sweep. The discovery calculation used maximal empty rectangles and a dense cell raster. Both computations agree on the demand and capacity of every recorded cut.

Run `node verify-three.mjs`. The first output line also checks the original 1,129 smaller release sets. The conclusion applies to these particular physical donor frames and fixed 350-square inventory.
