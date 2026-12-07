"use strict";

// The least significant bit is the western site. Initial A is identically zero.
function observations(length, word) {
  const mask = 2 ** length - 1;
  let a = 0;
  let b = word;
  const out = [];
  for (let t = 1; t <= 12; t++) {
    a = (a ^ ((a | b) << 1)) & mask;
    b = (b ^ (a | (b << 1))) & mask;
    if (t % 4 === 0) out.push(a);
  }
  return out;
}

function scalarObservations(length, word) {
  let a = Array(length).fill(0);
  let b = a.map((_, i) => (word >> i) & 1);
  const out = [];
  for (let t = 1; t <= 12; t++) {
    const c = a.map((v, i) => v ^ ((b[i - 1] || 0) | (a[i - 1] || 0)));
    b = b.map((v, i) => v ^ (c[i] | (b[i - 1] || 0)));
    a = c;
    if (t % 4 === 0) out.push(a.reduce((s, v, i) => s + v * 2 ** i, 0));
  }
  return out;
}

function wordOfMotif(motif, phase, length) {
  let word = 0;
  for (let i = 0; i < length; i++) word += Number(motif[(phase + i) % motif.length]) * 2 ** i;
  return word;
}

function check(equal, message) {
  if (!equal) throw new Error(message);
}

function run() {
  const n = 12;
  const mask = 2 ** n - 1;
  const edges = [];
  for (let word = 0; word < 2 ** (n + 1); word++) {
    const a = observations(n + 1, word);
    const b = scalarObservations(n + 1, word);
    check(a.every((v, i) => v === b[i]), "Independent updates disagree at word " + word);
    if (a.every(v => ((v >> n) & 1) === 0)) edges.push([word & mask, word >> 1]);
  }
  let live = new Set(Array.from({length: mask + 1}, (_, i) => i));
  const sizes = [];
  while (true) {
    const starts = new Set();
    const ends = new Set();
    for (const [u, v] of edges) {
      if (live.has(u) && live.has(v)) {
        starts.add(u);
        ends.add(v);
      }
    }
    const next = new Set([...live].filter(u => starts.has(u) && ends.has(u)));
    sizes.push(next.size);
    if (next.size === live.size) break;
    live = next;
  }
  const expected = new Set();
  for (const motif of ["0", "1", "01", "10010"]) {
    for (let phase = 0; phase < motif.length; phase++) {
      expected.add(wordOfMotif(motif, phase, n + 1));
    }
  }
  const finalEdges = edges.filter(([u, v]) => live.has(u) && live.has(v));
  const finalWords = new Set(finalEdges.map(([u, v]) => (v << 1) | (u & 1)));
  check(finalWords.size === 9 && [...expected].every(x => finalWords.has(x)), "Final cycles mismatch");
  check(sizes.join() === "416,99,33,20,13,11,10,9,9", "Pruning count mismatch");
  const anchored = [];
  let lastWords = [];
  for (let width = 1; width <= 6; width++) {
    const good = [];
    for (let word = 1; word < 2 ** width; word += 2) {
      if (scalarObservations(width, word).every(a => a === 0)) {
        good.push(Array.from({length: width}, (_, i) => (word >> i) & 1).join(""));
      }
    }
    anchored.push(good.length);
    if (good.length) lastWords = good;
  }
  check(anchored.join() === "1,2,4,4,2,0", "Anchored threshold mismatch");
  const ringCounts = [];
  for (let width = 1; width <= 14; width++) {
    let count = 0;
    const cycleMask = 2 ** width - 1;
    const left = w => ((w << 1) & cycleMask) | (w >> (width - 1));
    for (let word = 0; word <= cycleMask; word++) {
      let a = 0, b = word, good = true;
      for (let t = 1; t <= 12; t++) {
        a ^= left(a | b);
        b ^= a | left(b);
        if (t % 4 === 0 && a !== 0) { good = false; break; }
      }
      if (good) count++;
    }
    const predicted = 2 + (width % 2 === 0 ? 2 : 0) + (width % 5 === 0 ? 5 : 0);
    check(count === predicted, "Cyclic count mismatch at " + width);
    ringCounts.push(count);
  }
  return {all13BitInputs: 8192, edgeCount: edges.length, pruning: sizes, finalEdges: finalEdges.length,
    anchoredCounts: anchored, lastFiveBitAnchors: lastWords, ringCountsThrough14: ringCounts};
}

console.log(JSON.stringify(run(), null, 2));
