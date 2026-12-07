import fs from 'node:fs';

function verifyFieldSpoke(rows) {
  const stats = {
    fields: 0, triples: 0, radii: 0, centres: 0, impossible_radius: 0,
    coincident: 0, multiple_fresh: 0, old_only: 0, group_members: 0,
    distinct_stars: 0, groups: 0, largest_integer: 0
  };
  function checked(value) {
    if (!Number.isSafeInteger(value)) throw Error('Inexact integer arithmetic');
    stats.largest_integer = Math.max(stats.largest_integer, Math.abs(value));
    return value;
  }
  const pad = v => Array.from({length: 4}, (_, i) => v[i] ?? 0);
  const zero = pad([]);
  const equal = (u, v) => u.every((z, i) => z === v[i]);
  const add = (u, v) => u.map((z, i) => checked(z + v[i]));
  const sub = (u, v) => u.map((z, i) => checked(z - v[i]));
  const scale = (k, v) => v.map(z => checked(k * z));

  for (const row of rows) {
    const dimension = row.modulus.length;
    function step(v) {
      const top = v[dimension - 1];
      return zero.map((_, j) => j >= dimension ? 0
        : checked((j ? v[j - 1] : 0) - checked(row.modulus[j] * top)));
    }
    function mul(a, b) {
      let u = b;
      const result = zero.slice();
      for (let j = 0; j < dimension; j++) {
        for (let k = 0; k < dimension; k++) {
          result[k] = checked(result[k] + checked(a[j] * u[k]));
        }
        u = step(u);
      }
      return result;
    }
    const palette = row.palette.map(pad);
    const edge = Array.from({length: row.n}, () => Array(row.n).fill(zero));
    let offset = 0;
    for (let i = 0; i < row.n; i++) {
      for (let j = i + 1; j < row.n; j++) {
        edge[i][j] = edge[j][i] = palette[Number(row.word[offset++])];
      }
    }
    const old = new Set(row.old.map(triple => triple.join(',')));
    const hits = new Set();
    const groups = row.groups.map(g => ({
      words: new Set(g.stars), numerator: pad(g.numerator), denominator: pad(g.denominator)
    }));
    function inspectAnchor(a, b, c) {
      const A = edge[a][b], C = edge[a][c];
      const T = sub(add(A, C), edge[b][c]);
      const G = sub(scale(4, mul(A, C)), mul(T, T));
      if (equal(G, zero)) return;
      stats.triples++;
      const lengths = palette.map(v => mul(G, v));
      const basis = edge[a].map((y, i) => [
        mul(G, y), sub(add(A, y), edge[b][i]), sub(add(C, y), edge[c][i])
      ]);
      function inspectPoint(U, V, oldRadius) {
        const S = add(sub(mul(C, mul(U, U)), mul(T, mul(U, V))), mul(A, mul(V, V)));
        if (oldRadius !== null && !equal(S, lengths[oldRadius])) {
          stats.impossible_radius++;
          return;
        }
        const alpha = sub(scale(2, mul(C, U)), mul(T, V));
        const beta = sub(scale(2, mul(A, V)), mul(T, U));
        const numerators = basis.map(([Y, W, Z]) => sub(sub(add(S, Y), mul(alpha, W)), mul(beta, Z)));
        if (numerators.some(v => equal(v, zero))) {
          stats.coincident++;
          return;
        }
        const word = numerators.map(v => {
          const i = lengths.findIndex(oldLength => equal(oldLength, v));
          return i < 0 ? 4 : i;
        });
        const first = word.indexOf(4);
        if (first < 0) {
          stats.old_only++;
          return;
        }
        if (numerators.some((v, i) => word[i] === 4 && !equal(v, numerators[first]))) {
          stats.multiple_fresh++;
          return;
        }
        const key = word.join('');
        const matches = groups.filter(g => g.words.has(key)
          && equal(mul(g.denominator, numerators[first]), mul(G, g.numerator)));
        if (matches.length !== 1) throw Error('Invalid radius group in root '+row.id+': '+key);
        hits.add(key);
        stats.group_members++;
      }
      inspectPoint(A, C, null);
      stats.centres++;
      if (!old.has([a, b, c].join(','))) return;
      for (let i = 0; i < 4; i++) {
        for (let j = 0; j < 4; j++) {
          for (let k = 0; k < 4; k++) {
            inspectPoint(add(A, sub(palette[i], palette[j])), add(C, sub(palette[i], palette[k])), i);
            stats.radii++;
          }
        }
      }
    }
    for (let a = 0; a < row.n; a++)
      for (let b = a + 1; b < row.n; b++)
        for (let c = b + 1; c < row.n; c++) inspectAnchor(a, b, c);
    if (hits.size !== groups.reduce((s, g) => s + g.words.size, 0)) {
      throw Error('Unattained group member in root '+row.id);
    }
    stats.distinct_stars += hits.size;
    stats.groups += groups.length;
    stats.fields++;
  }
  return stats;
}

const file = new URL('four-coefficient-spokes.json', import.meta.url);
console.log(JSON.stringify(verifyFieldSpoke(JSON.parse(fs.readFileSync(file, 'utf8')))));
