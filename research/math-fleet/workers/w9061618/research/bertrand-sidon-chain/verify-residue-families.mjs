function verifyResidueFamilies() {
  const points = [], sums = new Set();
  let sidonSets = 0, checked = 0, admissible = 0;
  const families = [];
  for (let p = 1; p <= 9; p++) {
    for (let bits = 1; bits < 2 ** p; bits++) {
      let residues = 0;
      for (let k = 0; k < p; k++) residues += (bits >> k) & 1;
      for (let budget = residues; budget <= 6; budget++) {
        const t = Math.floor(budget / residues);
        families.push({p, bits, residues, budget, cutoff: p * t * t});
      }
    }
  }
  function audit() {
    sidonSets++;
    const highest = points.at(-1) ?? 0;
    for (const {p, bits, residues, budget, cutoff} of families) {
      if (highest > cutoff) continue;
      checked++;
      const exceptional = points.filter(x => ((bits >> (x % p)) & 1) === 0).length;
      if (exceptional > budget) continue;
      admissible++;
      const t = Math.floor(budget / residues);
      if (points.length > exceptional + 2 * residues * t || points.length > 3 * budget)
        throw Error('residue-family counting bound failed');
      if (points.length > 0) {
        const c = Math.ceil(cutoff / points.length ** 4);
        if (p > 324 * c * residues ** 2 * budget ** 2) throw Error('quartic obstruction failed');
      }
    }
  }
  function enumerate(start) {
    audit();
    for (let x = start; x <= 18; x++) {
      const fresh = [...points.map(y => y + x), 2*x];
      if (fresh.some(s => sums.has(s))) continue;
      points.push(x);
      for (const y of fresh) sums.add(y);
      enumerate(x + 1);
      points.pop();
      for (const y of fresh) sums.delete(y);
    }
  }
  enumerate(0);
  return {ground:[0,18],max_modulus:9,max_exception_budget:6,sidonSets,
    residue_family_configurations:families.length,cutoff_sets_checked:checked,admissible};
}
console.log(JSON.stringify(verifyResidueFamilies(), null, 2));
