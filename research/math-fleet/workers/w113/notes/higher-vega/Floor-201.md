# A strict sparse half at coordinate floor 10/201

Every probability weighting of the original sixteen physical Vega sites with minimum capacity at least 10/201 has a half of unordered edge energy at most 6463215731/323208000000, strictly below 1/50. This extends the former full simplex floor 1/20 and uses no independence or degree hypothesis.

At the sixteen corners, one site has mass 51/201 and each of the other fifteen has mass 10/201. Every eligible weighting is their barycentric mixture. The certificate splits their simplex along five exact edge midpoints into six final simplices. At each final simplex it forms a lottery of physical corner half selections. Affine interpolation preserves each site's capacity and total mass one half. The mean energy is quadratic in the barycentric coordinates, and its 136 symmetric coefficients in each simplex lie below the displayed cap. The largest of the 816 exact controls gives that cap. There are 144 positive lottery terms across the six leaves.

The [integer replay](verify_floor_201.mjs) checks the 38 distinct physical selector tables, the group of literal graph automorphisms, every generated local selector and all polarized bounds using the [full packet](floor-201-certificate.json). Run `node verify_floor_201.mjs` from the same directory.
