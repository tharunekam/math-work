// Run with Node.js 20 or later. No packages or downloaded data are used.
function leastOddFactors(bound) {
  const least = new Uint16Array(Math.floor(bound / 2) + 1);
  for (let p = 3; p * p <= bound; p += 2) {
    if (least[(p - 1) / 2]) continue;
    for (let n = p * p; n <= bound; n += 2 * p) {
      const index = (n - 1) / 2;
      if (least[index] === 0) least[index] = p;
    }
  }
  return least;
}

function oddFactors(n, least) {
  while (n % 2 === 0) n /= 2;
  const factors = [];
  while (n > 1) {
    const p = least[(n - 1) / 2] || n;
    let exponent = 0;
    do {
      n /= p;
      exponent++;
    } while (n % p === 0);
    factors.push([p, exponent]);
  }
  return factors;
}

function descendantTree(prime, least) {
  const stack = [prime];
  const vertices = new Set();
  const edges = [];
  while (stack.length) {
    const q = stack.pop();
    if (vertices.has(q)) continue;
    vertices.add(q);
    for (const [r, exponent] of oddFactors(q + 1, least)) {
      if (r === 53) continue;
      if (exponent > 1) return null;
      edges.push([r, q]);
      stack.push(r);
    }
  }
  return {prime, vertices: [...vertices], edges};
}

function admissible(trees, threeDividesM = false) {
  const donor = new Map([[5, 2], [3, 5], [7, 13]]);
  if (threeDividesM) donor.set(13, 2);
  const vertices = new Set([3, 5, 7, 13]);
  for (const tree of trees) {
    for (const [recipient, source] of tree.edges) {
      if (donor.has(recipient) && donor.get(recipient) !== source) return false;
      donor.set(recipient, source);
    }
    for (const q of tree.vertices) vertices.add(q);
  }
  let numerator = 1n, denominator = 1n;
  for (const q of vertices) {
    numerator *= BigInt(q + 1);
    denominator *= BigInt(q);
  }
  return numerator < 2n * denominator;
}

function maximumPaths(trees, threeDividesM) {
  let best = [];
  function visit(i, selected, used) {
    if (selected.length + trees.length - i <= best.length) return;
    if (i === trees.length) {
      best = selected.map(tree => tree.prime);
      return;
    }
    const tree = trees[i];
    if (!tree.vertices.some(v => used.has(v)) &&
        !(threeDividesM && tree.vertices.includes(13)) &&
        admissible([...selected, tree], threeDividesM)) {
      visit(i + 1, [...selected, tree], new Set([...used, ...tree.vertices]));
    }
    visit(i + 1, selected, used);
  }
  visit(0, [], new Set());
  return best;
}

function census(bound) {
  if (!Number.isSafeInteger(bound) || bound < 31 || bound > 0xffffffff - 2) {
    throw Error("Bound must be an integer from 31 through 4294967293");
  }
  const least = leastOddFactors(bound + 1);
  const survivors = [];
  let primeCandidates = 0;
  for (let r = 31; r <= bound; r += 42) {
    if (least[(r - 1) / 2]) continue;
    primeCandidates++;
    const tree = descendantTree(r, least);
    if (tree && admissible([tree])) survivors.push(tree);
  }
  const endpoints = [descendantTree(13, least), ...survivors];
  const capacities = [];
  for (let j = 1; j <= endpoints.length; j++) {
    const partial = endpoints.slice(0, j);
    const arbitrary = maximumPaths(partial, false);
    const multipleOfThree = maximumPaths(partial, true);
    capacities.push({through: partial[j-1].prime, arbitrary, multipleOfThree});
  }
  return {bound, primeCandidates, survivors, capacities};
}

const limit = Number(process.argv[2] ?? 46_019_263);
console.log(JSON.stringify(census(limit), null, 2));
