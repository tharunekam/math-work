function analyzeSixPointPackets() {
  const vertices = [0, 1, 2, 3, 4, 5];
  function subsets(k, v = vertices) {
    if (!k) return [[]];
    if (!v.length) return [];
    return [...subsets(k - 1, v.slice(1)).map(s => [v[0], ...s]), ...subsets(k, v.slice(1))];
  }
  const triples = subsets(3);
  const index = new Map(triples.map((s, i) => [s.join(), i]));
  const packets = subsets(4).map(q => subsets(3, q).map(x => index.get(x.join())));
  const five = subsets(5).map(q => subsets(3, q).map(x => index.get(x.join())));
  const stats = {colorings: 1 << triples.length, packets: 0, evenPackets: 0, admissibleEven: 0,
    admissibleFourFour: 0, admissibleFiveThree: 0, middleMismatches: 0, masksSeen: []};
  const allowed = new Set([0, 1, 3, 7, 15, 14, 12, 8]);
  for (let mask = 0; mask < stats.colorings; ++mask) {
    let even = true, packet = true;
    const bit = i => (mask >>> i) & 1;
    for (const q of packets) {
      const u = q.reduce((word, i, j) => word | (bit(i) << j), 0);
      if (!allowed.has(u)) {packet = false; break;}
      if ((bit(q[0]) ^ bit(q[1]) ^ bit(q[2]) ^ bit(q[3])) !== 0) even = false;
    }
    if (!packet) continue;
    stats.packets += 1;
    const interior = vertices.slice(1, 5).map(i => bit(index.get([0, i, 5].join())));
    const middleRule = triples.every((t, i) => bit(i) === interior[t[1] - 1]);
    if (middleRule !== even) stats.middleMismatches += 1;
    if (!even) continue;
    stats.evenPackets += 1;
    stats.masksSeen.push(interior.join(""));
    const admitsTrueFive = five.some(q => q.every(i => bit(i) === 1));
    const admitsFalseSix = mask === 0;
    if (!admitsTrueFive && !admitsFalseSix) {
      stats.admissibleEven += 1;
      const positiveInterior = interior.filter(Boolean).length;
      if (positiveInterior === 2) stats.admissibleFourFour += 1;
      else if (positiveInterior === 1) stats.admissibleFiveThree += 1;
      else throw Error("unexpected chain shape");
    }
  }
  stats.masksSeen.sort();
  return stats;
}

console.log(JSON.stringify(analyzeSixPointPackets(), null, 2));
