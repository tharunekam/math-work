"use strict";

// Direct checks on integer rows. All distances and triple sums use BigInt.
function assert(test, why) {
  if (!test) throw Error(why);
}

function build(n) {
  const h = Math.floor(n / 2);
  const whole = Math.floor(h / 2);
  const partial = h % 2;
  const odd = n % 2;
  const F = [];
  const B = [];
  const site = (x, color, block) => F.push({x, color, block});
  for (let j = 0; j < whole + partial; ++j) {
    const U = 32n ** BigInt(4 * j + 1);
    const V = 32n * U;
    const Z = 32n * V;
    const T = 32n * Z;
    B.push(T, T + U, T + V, T + U - V - 1n);
    site(T, 0, j);
    site(T + V + 1n, 1, j);
    if (j < whole) {
      site(T + U, 0, j);
      site(T + U - V, 1, j);
    }
    if (j === 0 && odd) {
      B.push(T + Z);
      site(T + U - Z, 2, j);
    }
  }
  assert(F.length === n, "wrong row length");
  return {F, B};
}

function tripleCount(row) {
  const sums = new Set();
  for (let i = 0; i < row.length; ++i) {
    for (let j = i; j < row.length; ++j) {
      for (let k = j; k < row.length; ++k) {
        const sum = String(row[i] + row[j] + row[k]);
        assert(!sums.has(sum), "triple collision");
        sums.add(sum);
      }
    }
  }
  return sums.size;
}

function check(n) {
  const {F, B} = build(n);
  const triples = tripleCount(F.map(v => v.x)) + tripleCount(B);
  const gaps = new Set();
  const abs = a => a < 0n ? -a : a;
  for (let i = 0; i < B.length; ++i) {
    for (let j = 0; j < i; ++j) gaps.add(String(abs(B[i] - B[j])));
  }
  let P = 0;
  for (let i = 0; i < n; ++i) {
    for (let j = 0; j < i; ++j) {
      const a = F[i], b = F[j];
      const actual = gaps.has(String(abs(a.x - b.x)));
      const predicted = a.color === b.color || a.block === b.block;
      assert(actual === predicted, "wrong shared gap");
      if (actual) P++;
    }
  }
  const h = Math.floor(n / 2);
  assert(P === h * h + h - (h % 2) + 4 * (n % 2), "wrong edge total");
  // Enumerate every translation and reflection through any site of F.
  const translations = new Map();
  const reflections = new Map();
  for (const a of F) {
    for (const b of B) {
      const d = String(a.x - b), s = String(a.x + b);
      translations.set(d, 1 + (translations.get(d) || 0));
      reflections.set(s, 1 + (reflections.get(s) || 0));
    }
  }
  const maxAlignment = Math.max(...translations.values(), ...reflections.values());
  assert(maxAlignment === h, "wrong maximum alignment");
  return {triples, edges:P};
}

let triples = 0, edges = 0;
for (let n = 10; n <= 55; ++n) {
  const result = check(n);
  triples += result.triples;
  edges += result.edges;
}
console.log(JSON.stringify({first:10,last:55,rows:46,triples,edges}));
