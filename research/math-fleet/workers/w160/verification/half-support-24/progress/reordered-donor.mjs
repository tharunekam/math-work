// Endpoints are integer weight vectors scaled by 256. A donor has {points,codes}.
// codes is an array of ten-selector policy rows, without the integer masses.
export function nearbyReorderedPolicies(points, donors, limit = 8) {
  const ranked = donors.map(donor => {
    let distance = 0;
    const indices = points.map(point => {
      let least = Infinity, best = 0;
      for (const [j, other] of donor.points.entries()) {
        let delta = 0;
        for (let k = 0; k < point.length; k++) delta += Math.abs(point[k] - other[k]);
        if (delta < least) {
          least = delta;
          best = j;
        }
      }
      distance += least;
      return best;
    });
    return { donor, distance, indices };
  }).sort((a, b) => a.distance - b.distance);
  const suggestions = [];
  for (const { donor, indices } of ranked.slice(0, limit)) {
    for (const codes of donor.codes) suggestions.push(indices.map(j => codes[j]));
  }
  return suggestions;
}

// The producer gets no authority to classify a cell. All 55 mixed bounds are
// established on its actual ten endpoints by the search's separate checkLeaf.
export function transferCell(points, path, edges, donors, policySearch, checkLeaf, budget = 2) {
  const seeds = nearbyReorderedPolicies(points, donors);
  const seed = 19000 + parseInt("1" + path, 2);
  const result = policySearch(points, edges, budget, seed, seeds);
  if (!result.policies) return null;
  checkLeaf(points, result.policies, edges);
  return result.policies;
}
