/** Enumerate the two 45-site halves of a four-term-progression-free board.
 * Each of the twelve masks is a fourteen-point subset of the last 23 sites.
 * Coordinates in a returned pair increase from the physical left edge.
 */
export const tails = [
  6003255, 6003259, 7033703, 7220461, 7452855, 7461431,
  7562603, 7576119, 7744743, 7744749, 7744967, 7769799
];

const bits = Array.from({length: 90}, (_, i) => 1n << BigInt(i));
const halfMask = (1n << 45n) - 1n;

function pop(word) {
  let total = 0;
  for (; word; word &= word - 1n) total++;
  return total;
}

function reverseHalf(word) {
  let out = 0n;
  for (let i = 0; i < 45; i++) if (word & bits[i]) out |= bits[44-i];
  return out;
}

export function isFree(word, length) {
  for (let d = 1n; 3n*d < BigInt(length); d++) {
    if (word & (word >> d) & (word >> (2n*d)) & (word >> (3n*d))) return false;
  }
  return true;
}

export function enumerateRightWords() {
  const result = tails.map(() => []);
  for (let near = 63; near < 2**22;) {
    if (isFree(BigInt(near), 22)) {
      for (let j = 0; j < tails.length; j++) {
        const word = BigInt(near) | (BigInt(tails[j]) << 22n);
        if (isFree(word, 45)) result[j].push(Number(word));
      }
    }
    const bit = near & -near;
    const next = near + bit;
    near = next + Math.floor(((next ^ near) / bit) / 4);
  }
  return result;
}

const progressions = [];
for (let a = 0; a < 90; a++) {
  for (let d = 1; a + 3*d < 90; d++) {
    const edge = bits[a] | bits[a+d] | bits[a+2*d] | bits[a+3*d];
    if (edge >> 45n) progressions.push([edge & halfMask, edge >> 45n]);
  }
}

export function opposite(rightWord, goal, collectAll = false) {
  // Reflect so the held right half is on the low side. Each compatible
  // progression forbids its residual subset on the variable half.
  const fixed = reverseHalf(BigInt(rightWord));
  const raw = progressions.filter(([held]) => (held & fixed) === held).map(([, free]) => free);
  let forbidden = 0n;
  for (const edge of raw) if (!(edge & (edge-1n))) forbidden |= edge;
  const unique = [...new Set(raw.filter(edge => !(edge & forbidden)))];
  unique.sort((a,b) => pop(a)-pop(b));
  const constraints = [];
  for (const edge of unique) {
    if (!constraints.some(smaller => (edge & smaller) === smaller)) constraints.push(edge);
  }

  let nodes = 0;
  const all = [];
  function fill(yes, available, needed) {
    if (!needed) { all.push(reverseHalf(yes).toString()); return; }
    for (let x = available; pop(x) >= needed; x &= x-1n) {
      const bit = x & -x;
      fill(yes | bit, x ^ bit, needed-1);
    }
  }

  function visit(yes, available, needed, edges) {
    nodes++;
    let blocked = 0n;
    for (const edge of edges) {
      if (!edge) return null;
      if (!(edge & (edge-1n))) blocked |= edge;
    }
    if (blocked) {
      available &= ~blocked;
      edges = edges.filter(edge => !(edge & blocked));
    }
    if (!needed) {
      if (!collectAll) return yes;
      all.push(reverseHalf(yes).toString());
      return null;
    }
    if (pop(available) < needed) return null;
    if (!edges.length) {
      if (collectAll) { fill(yes, available, needed); return null; }
      for (let i = 0; i < needed; i++) {
        yes |= available & -available;
        available &= available-1n;
      }
      return yes;
    }
    let packed = 0n, spare = pop(available)-needed;
    const votes = new Map();
    for (const edge of edges) {
      if (!(edge & packed)) {
        packed |= edge;
        if (--spare < 0) return null;
      }
      const size = pop(edge), weight = size === 2 ? 16 : size === 3 ? 4 : 1;
      for (let x = edge; x; x &= x-1n) {
        const bit = x & -x;
        votes.set(bit, (votes.get(bit) || 0)+weight);
      }
    }
    let pick = 0n, high = 0;
    for (const [bit, score] of votes) if (score > high) { high = score; pick = bit; }
    const included = visit(yes | pick, available ^ pick, needed-1, edges.map(edge => edge & ~pick));
    return included ?? visit(yes, available ^ pick, needed, edges.filter(edge => !(edge & pick)));
  }

  const found = visit(0n, halfMask ^ forbidden, goal, constraints);
  return {nodes, word: found === null ? (all[0] ?? null) : reverseHalf(found).toString(), all};
}
