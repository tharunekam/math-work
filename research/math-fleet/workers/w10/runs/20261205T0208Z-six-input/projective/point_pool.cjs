/* Regenerate the archived point pools, without rerunning its clique search. */
const fs = require('fs');
const path = require('path');
const base = path.join(__dirname, '../literature');
const old = fs.readFileSync(path.join(base, 'published-dn.cjs'), 'utf8').split("const fs = require('fs');")[0];
const {Q, q, pointadd} = new Function(old + 'return {Q,q,pointadd};')();
const source = JSON.parse(fs.readFileSync(path.join(base, 'campbell-chords/curves.json')));
const prior = fs.readFileSync(path.join(base, 'campbell-chords/radius6.jsonl'), 'utf8').trim().split('\n').map(JSON.parse);
const radius = Number(process.argv[2] || '6');
for (const [index, row] of source.entries()) {
  const F = row.F.map(BigInt);
  const gens = row.xs.map((x, i) => [Q(x), Q(row.ys[i])]);
  const torsion = row.roots.map(r => [q(...r.split('/').map(BigInt)), Q(0)]);
  const plus = gens.map(P => {
    const multiples = [null];
    for (let j = 1; j <= radius; j++) multiples.push(pointadd(F, multiples[j - 1], P));
    return multiples;
  });
  const xs = new Map();
  function visit(j, left, P, used) {
    if (j === gens.length) {
      if (used) for (const T of [null, ...torsion]) {
        const R = pointadd(F, P, T);
        if (R && R[1][0]) xs.set(R[0].join('/'), R[0]);
      }
      return;
    }
    visit(j + 1, left, P, used);
    for (let h = 1; h <= left; h++) {
      const M = plus[j][h];
      visit(j + 1, left - h, pointadd(F, P, M), true);
      if (used) {
        const minus = M && [M[0], [-M[1][0], M[1][1]]];
        visit(j + 1, left - h, pointadd(F, P, minus), true);
      }
    }
  }
  visit(0, radius, null, false);
  if (radius === 6 && xs.size !== prior[index].n) throw Error('published cardinality mismatch');
  process.stdout.write(JSON.stringify({curve:index, xs:[...xs.keys()]}) + '\n');
}
