'use strict';

// Exhaust all unordered ternary sums after appending a quadratic moment block.
function verify(p, seed) {
  const residues = new Set(Array.from({length:p}, (_, x) => x*x % p));
  let d = 2;
  while (residues.has(d)) d++;
  const b = 3*p;
  const R = Math.max(...seed, 1);
  if (R > p*p) throw Error('old endpoint exceeds scale');
  const U = b*b;
  const T = 4*(U+R);
  const L = 4*(T+U+R);
  const oldAndNew = [...seed];
  const subfield = [];
  for (let j=0; j<p; j++) {
    for (let i=0; i<p; i++) {
      const c = (i*i+d*j*j) % p;
      const e = 2*i*j % p;
      const f = (c*i+d*e*j) % p;
      const g = (c*j+e*i) % p;
      const x = T+f+b*g+L*(c+b*i+b*b*e+b*b*b*j);
      if (!Number.isSafeInteger(3*x) || x <= R) throw Error('invalid site');
      oldAndNew.push(x);
      if (j===0) subfield.push(x);
    }
  }
  const row = oldAndNew.sort((x,y)=>x-y);
  const sums = new Set();
  for (let a=0; a<row.length; a++) {
    for (let b=a; b<row.length; b++) {
      for (let c=b; c<row.length; c++) {
        const sum = row[a]+row[b]+row[c];
        if (sums.has(sum)) throw Error('repeated unordered sum '+sum);
        sums.add(sum);
      }
    }
  }
  if (sums.size !== row.length*(row.length+1)*(row.length+2)/6) {
    throw Error('wrong total');
  }
  return {p, quadratic_nonresidue:d, seed, sites:row.length,
    max_site:Math.max(...row), subfield_max:Math.max(...subfield),
    unordered_triples:sums.size};
}
function replay() {
  return [[5,[0,1,4,14]],[7,[2,3,6,16]],[11,[0,3,8,26,43]],[13,[0,3,18,26,43]]]
    .map(([p,seed])=>verify(p,seed));
}
if (typeof module!=='undefined' && require.main===module) {
  console.log(JSON.stringify(replay(), null, 2));
}
