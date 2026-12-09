'use strict';

// Generalized arc consistency for the existence of a rank shared by at least
// minimum of the selected edges. Domains are positive rank bitmasks.
function repeatedRank(domains, edges, minimum) {
  const counts = Array(9).fill(0);
  for (const edge of edges) {
    for (let mask = domains[edge]; mask; mask &= mask-1) {
      counts[31-Math.clz32(mask & -mask)]++;
    }
  }
  let candidates = 0;
  let hasSpareEdge = false;
  for (let rank = 0; rank < counts.length; rank++) {
    if (counts[rank] >= minimum) candidates |= 1 << rank;
    if (counts[rank] > minimum) hasSpareEdge = true;
  }
  if (!candidates) return {ok:false, rule:'common-mate-contact-chords'};
  if (hasSpareEdge) return {ok:true, changed:false};
  let changed = false;
  for (const edge of edges) {
    if ((domains[edge] & candidates) !== candidates) continue;
    const next = domains[edge] & candidates;
    if (next !== domains[edge]) { domains[edge] = next; changed = true; }
  }
  return {ok:true, changed};
}
module.exports = {repeatedRank};
