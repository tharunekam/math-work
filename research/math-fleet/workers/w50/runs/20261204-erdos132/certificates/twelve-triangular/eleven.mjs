const labels = [0, 3, 9, 12, 21, 27];
const anchors = [[0, 0], [2, 1], [1, 2]];

function level([u, v], [x, y]) {
  const a = u - x;
  const b = v - y;
  return a * a - a * b + b * b;
}

function compatible(p, q) {
  return labels.includes(level(p, q));
}

// For a site within the largest radius of the origin, 4Q ≤ 108.
// The identities 4Q = 3u² + (2v-u)² = 3v² + (2u-v)² bound both coordinates by 6.
const candidates = [];
for (let u = -6; u <= 6; u++) {
  for (let v = -6; v <= 6; v++) {
    const p = [u, v];
    if (anchors.every(a => compatible(p, a)) && anchors.every(a => level(p, a) !== 0)) {
      candidates.push(p);
    }
  }
}

const profiles = new Map();
let visited = 0;
function extend(chosen, remaining) {
  visited++;
  if (chosen.length === 11) {
    const frequencies = [0, 0, 0, 0, 0];
    for (let j = 1; j < chosen.length; j++) {
      for (let i = 0; i < j; i++) {
        const colour = labels.indexOf(level(chosen[i], chosen[j]));
        if (colour < 1) throw Error("Incompatible site pair");
        frequencies[colour - 1]++;
      }
    }
    const key = frequencies.join(",");
    const previous = profiles.get(key);
    if (previous) previous.count++;
    else profiles.set(key, {frequencies, count: 1, example: chosen});
    return;
  }
  for (let i = 0; i <= remaining.length - (11 - chosen.length); i++) {
    const p = remaining[i];
    extend([...chosen, p], remaining.slice(i + 1).filter(q => compatible(p, q)));
  }
}
extend(anchors, candidates);
const rows = Array.from(profiles.values()).sort((a, b) => a.frequencies[0] - b.frequencies[0]);
const counts = rows.map(r => [r.frequencies, r.count]);
const expected = [[[18,12,10,12,3],21], [[20,12,10,10,3],30], [[21,13,10,9,2],66]];
if (candidates.length !== 24 || JSON.stringify(counts) !== JSON.stringify(expected)) {
  throw Error("Unexpected eleven-point chart census");
}
process.stdout.write(JSON.stringify({
  anchors, labels, candidate_sites: candidates.length + anchors.length,
  branches_visited: visited, anchored_configurations: rows.reduce((s, row) => s + row.count, 0),
  profiles: rows
}, null, 2) + "\n");
