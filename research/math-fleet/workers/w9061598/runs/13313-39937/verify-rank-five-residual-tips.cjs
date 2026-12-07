'use strict';
const {integerRoot, selfTest} = require('./verify-fixed-residual-successors.cjs');

// Complete list of unsaturated small prime sources in each of the three
// surviving twelve-prime states of a76d806f2a4c416117bafc29d30febc37db8c043.
const rows = [[79873,524287,852031,1039917313,141928988671,1099376361463],[223,852031,1048447,1039917313,83752751101,397156531711,1451917058047],[852031,1048447,1039917313,83752751101,397156531711,1167320809471]];
const A = 13313n, B = 39937n;
const F = 1238926361552897n;
const P = 93461639715357977769163558199606896584051237541638188580280321n;
const C = (2n**3328n+1n) / ((2n**256n+1n)*A*B);

function enumerateSubsets(tips) {
  let products = [1n];
  for (const p of tips) products = products.concat(products.map(d => d*BigInt(p)));
  return products.filter(d => d%512n === 1n);
}
function* supports(d, limit) {
  for (let f=d; f<=limit; f*=F) {
    if (f%6656n !== 1n) continue;
    for (let p=f; p<=limit; p*=P) {
      for (let b=p; b<=limit; b*=B) {
        for (let h=b; h<=limit; h*=A) yield h;
      }
    }
  }
}
function check(d, floorBits, parity) {
  let direct=0, count=0, roots=0, residues=0;
  for (const h of supports(d,(C+1n)/2n)) {
    if (h===1n || h%3n!==1n) continue;
    ++direct;
    if (C%(2n*h-1n)===0n) throw Error('direct divisor at '+h);
  }
  const lower=1n<<BigInt(floorBits);
  for (const h of supports(d,C/(2n*lower*lower))) {
    const value=C/(2n*h), hex=value.toString(16);
    const log2floor=4*(hex.length-1)+parseInt(hex[0],16).toString(2).length-1;
    ++count;
    for (let e=2; e<=Math.floor(log2floor/floorBits); ++e) {
      // Since C = r^a*s, C is 2 modulo 3 and s is 1, a is odd.
      // If h*r^b=(s+1)/2 then b is even exactly when h is 1 modulo 3.
      if (parity && ((e%2===1)!==(h%3n===1n))) continue;
      const r=integerRoot(value,e,hex)+1n;
      ++roots;
      if (r%39936n!==13313n) continue;
      ++residues;
      if (C%r===0n) throw Error('recovered divisor '+r+' from '+h+' at '+e);
    }
  }
  return {d:String(d),direct,supports:count,roots,residues};
}
selfTest();
const floorBits = Number(process.argv[2] || '24');
if (![24,43].includes(floorBits)) throw Error('supported lower bounds are 24 and 43 bits');
const sets = rows.map(enumerateSubsets);
const supportsUnion=new Set(sets.flat());
const results=Array.from(supportsUnion,d=>check(d,floorBits,floorBits===43));
console.log(JSON.stringify({floorBits,subsets:sets.map(s=>s.map(String)),results},null,2));
