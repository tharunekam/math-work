import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const base = pathToFileURL(resolve(process.argv[2], 'longest-path/complete') + '/');
const { verifyDirect } = await import(new URL('direct/verify.mjs', base));
const { unpackWire } = await import(new URL('direct/packed/wire.mjs', base));
const { expandBank } = await import(new URL('direct/packed/permutations.mjs', base));

function popcount(mask) {
  let count = 0;
  for (let bits = mask; bits; bits &= bits - 1) count++;
  return count;
}

function profile(order, wire, bank, verify) {
  const score = {
    order, pivots: 0, pairs: 0, markChecks: 0, badQuota: 0, geometricWitnesses: 0,
    tableEntries: 0, scalarCardCalls: 0, scalarCardUniverseVisits: 0, packedSubtractions: 0
  };
  function pivot(event, u, rows, marks) {
    score.pivots++;
    const size = rows.length;
    function degree(vertex) {
      score.scalarCardCalls++;
      score.scalarCardUniverseVisits += size;
      return popcount(rows[vertex]);
    }
    const thresholds = rows.map(row => {
      const afterOne = row & (row - 1);
      const afterTwo = afterOne & (afterOne - 1);
      const afterThree = afterTwo & (afterTwo - 1);
      score.packedSubtractions += 3;
      return {two: afterOne !== 0, three: afterTwo !== 0, four: afterThree !== 0};
    });
    let badNeighbors = marks;
    for (let v = 0; v < size; v++) {
      if (thresholds[v].four) badNeighbors |= 1 << v;
    }
    score.tableEntries += size;

    const scalarMark = degree(u) === 2 && popcount(marks) < 2 &&
      rows.every((_, v) => !(rows[u] & (1 << v)) || (!(marks & (1 << v)) && degree(v) < 4));
    const packedMark = thresholds[u].two && !thresholds[u].three &&
      !(marks & (marks - 1)) && !(rows[u] & badNeighbors);
    if (scalarMark !== packedMark) throw Error('mark test differs at event ' + event);
    score.markChecks++;

    for (let v = 0; v < size; v++) {
      const marked = Boolean(marks & (1 << v));
      const missing = !(rows[v] & (1 << u));
      const scalarQuota = missing && ((marked && degree(v) >= 2) ||
        (degree(v) >= 3 && rows.some((_, w) =>
          Boolean(rows[v] & (1 << w)) && (Boolean(marks & (1 << w)) || degree(w) >= 4))));
      const hasBadNeighbor = Boolean(rows[v] & badNeighbors);
      const packedQuota = missing && ((marked && thresholds[v].two) ||
        (thresholds[v].three && hasBadNeighbor));
      if (scalarQuota !== packedQuota) throw Error('quota test differs at event ' + event);
      score.pairs++;
      if (scalarQuota) score.badQuota++;
      if (hasBadNeighbor) score.geometricWitnesses++;
    }
  }
  const checked = verify(order, wire, bank, {pivot});
  return {...score, events: checked.nodes, embeddings: checked.embeddings};
}
const rows = [];
for (let order = 3; order <= 21; order++) {
  const filename = 'direct/packed/order' + String(order).padStart(2, '0') + '.json';
  const packet = JSON.parse(readFileSync(new URL(filename, base), 'utf8'));
  const wire = unpackWire(Buffer.from(packet.wire, 'base64'));
  const bank = expandBank(order, Buffer.from(packet.bank, 'base64'));
  rows.push(profile(order, wire, bank, verifyDirect));
}
console.log(JSON.stringify(rows, null, 2));
