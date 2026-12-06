// Exhaust every color class compatible with the fixed matching 01,23,45,67.
// Run with node verify-eight.mjs. No modules or packages are required.
function popcount(value) {
  let weight = 0;
  while (value) {
    value &= value - 1;
    weight++;
  }
  return weight;
}

const subsets = Array.from({length: 256}, (_, i) => i);
const edges = subsets.filter(mask => popcount(mask) === 2);
const blocks = subsets.filter(mask => [2, 3].includes(popcount(mask)));
const tests = subsets.filter(mask => [4, 6].includes(popcount(mask)));

function inducedEdges(vertices) {
  let mask = 0;
  for (let i = 0; i < edges.length; i++) {
    if ((edges[i] & vertices) === edges[i]) mask |= 1 << i;
  }
  return mask;
}

const edgeSets = subsets.map(inducedEdges);
const matching = [3, 12, 48, 192].reduce((mask, pair) => mask | edgeSets[pair], 0);
const testBits = tests.map((_, k) => 1n << BigInt(k));

function paritySignature(classEdges) {
  let signature = 0n;
  for (let i = 0; i < tests.length; i++) {
    const edgesSeen = popcount(classEdges & edgeSets[tests[i]]);
    if (edgesSeen > 0 && edgesSeen % 2 === 0) signature |= testBits[i];
  }
  return signature;
}

const classes = [];
function enumerateClasses(start, vertices, coloredEdges) {
  if (coloredEdges) {
    const signature = paritySignature(coloredEdges);
    if (signature !== 0n) classes.push({coloredEdges, signature});
  }
  for (let i = start; i < blocks.length; i++) {
    const block = blocks[i];
    if ((vertices & block) === 0 && (edgeSets[block] & matching) === 0) {
      enumerateClasses(i + 1, vertices | block, coloredEdges | edgeSets[block]);
    }
  }
}
enumerateClasses(0, 0, 0);
if (classes.length !== new Set(classes.map(row => row.coloredEdges)).size) {
  throw new Error("duplicate color class");
}
const togglers = testBits.map(bit => classes.filter(row => (row.signature & bit) !== 0n));
let nodes = 0;

function complete(occupied, signature) {
  nodes++;
  if (signature === 0n) return true;
  let options;
  for (let i = 0; i < tests.length; i++) {
    if ((signature & testBits[i]) === 0n) continue;
    const feasible = togglers[i].filter(row => (row.coloredEdges & occupied) === 0);
    if (!feasible.length) return false;
    if (!options || feasible.length < options.length) options = feasible;
  }
  for (const color of options) {
    if (complete(occupied | color.coloredEdges, signature ^ color.signature)) return true;
  }
  return false;
}

const feasible = complete(matching, paritySignature(matching));
if (tests.length !== 98 || classes.length !== 1368 || nodes !== 51039 || feasible) {
  throw new Error("unexpected eight-point result");
}

// On seven affine points in F_3^2, color each edge by its direction.
// On an eighth anchor use a fresh color separately for each incident edge.
function shade(a, b) {
  if (b === 7) return 4 + a;
  const dx = (b % 3 - a % 3 + 3) % 3;
  const dy = (Math.floor(b / 3) - Math.floor(a / 3) + 3) % 3;
  if (dx === 0) return 3;
  return (dy * dx) % 3;
}
const losses = subsets.map(vertices => {
  const colors = new Set();
  let edgeCount = 0;
  for (let a = 0; a < 8; a++) for (let b = a + 1; b < 8; b++) {
    if ((vertices & (1 << a)) && (vertices & (1 << b))) {
      colors.add(shade(a, b));
      edgeCount++;
    }
  }
  return edgeCount - colors.size;
});
const histogram = {};
for (const value of losses) histogram[value] = (histogram[value] || 0) + 1;
const smallestOdd = Math.min(...losses.filter(loss => loss % 2 === 1));
const six = 63;
if (losses[six] !== 11 || losses[255] !== 17 || smallestOdd !== 11 ||
    subsets.some(mask => mask !== six && (mask & six) === mask && losses[mask] % 2 === 1)) {
  throw new Error("unexpected affine example");
}
console.log(JSON.stringify({tests: tests.length, compatibleClasses: classes.length,
  nodes, completion: feasible, sharpSixLoss: losses[six], eightLoss: losses[255],
  smallestOdd, affineMaskHistogram: histogram}));
