// Enumerate all optimal rows under a preloaded integral equality coordinate.
// Run in Node.js with: node anchored_global_frontier.mjs
function add(grid, x, ceiling) {
  const next = [...grid];
  const positive = BigInt(x);
  const negative = BigInt(ceiling - x);
  for (let p = 0; p <= 3; p++) {
    for (let q = 1; q <= 2; q++) {
      const i = p * 3 + q;
      next[i] |= next[i - 1] << negative;
    }
  }
  for (let p = 1; p <= 3; p++) {
    for (let q = 0; q <= 2; q++) {
      const i = p * 3 + q;
      next[i] |= next[i - 3] << positive;
    }
  }
  return next;
}

function hasBit(bits, index) {
  return ((bits >> BigInt(index)) & 1n) === 1n;
}

function anchored(n, p, q, crossCheck) {
  const deadlines = Array.from({length:n+1}, (_, i) => Math.floor(p*i**3/q));
  const anchors = [];
  for (let i = 1; i <= n; i++) {
    if (p*i**3 % q === 0) anchors.push(i);
  }
  if (anchors.length !== 1) throw new Error("Expected exactly one integral equality coordinate");
  const rank = anchors[0];
  const anchor = deadlines[rank];
  const ceiling = deadlines[n];
  const zero = Array(12).fill(0n);
  zero[0] = 1n;
  const seed = add(add(zero, 0, ceiling), anchor, ceiling);
  const row = [0];
  const levels = Array(n).fill(0);
  const leaves = [];

  function visit(grid) {
    const depth = row.length;
    levels[depth-1]++;
    if (depth === n) {
      leaves.push([...row]);
      return;
    }
    const nextRank = depth+1;
    if (nextRank === rank) {
      row.push(anchor);
      visit(grid);
      row.pop();
      return;
    }
    const lower = row[depth-1]+1;
    const upper = nextRank < rank ? Math.min(deadlines[nextRank], anchor-1) : deadlines[nextRank];
    const one = grid[11] >> BigInt(2*ceiling);
    const two = grid[10] >> BigInt(ceiling);
    const three = grid[9];
    let members, sums;
    if (crossCheck) {
      members = depth < rank ? [...row, anchor] : row;
      sums = new Set();
      for (const a of members) {
        for (const b of members) {
          for (const c of members) sums.add(a+b+c);
        }
      }
    }
    for (let x = lower; x <= upper; x++) {
      const blocked = hasBit(one, x) || hasBit(two, 2*x) || hasBit(three, 3*x);
      if (crossCheck) {
        const direct = sums.has(3*x) || members.some(a => sums.has(2*x+a) ||
          members.some(b => sums.has(x+a+b)));
        if (blocked !== direct) throw new Error("Grid and direct collision predicates disagree");
      }
      if (blocked) continue;
      row.push(x);
      visit(add(grid, x, ceiling));
      row.pop();
    }
  }
  visit(seed);
  return {rank:n, numerator:p, denominator:q, anchorRank:rank, anchor, levels,
    states:levels.reduce((total, count) => total+count, 0), leaves};
}

for (const [n, p, q] of [[9,278,729], [10,215,512], [11,119,256]]) {
  console.log(JSON.stringify(anchored(n,p,q,process.argv.includes("--cross-check"))));
}
