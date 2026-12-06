'use strict';

// Calibrate the reverse method against direct squarefree subsets and prime pairs,
// with no denominator reconstruction, rank sieving, or pruning by ratio.
const { enumerate, invertEuler, makePrimes } = require('./critical-parent-inverse.js');
function prime(n) {
  if (n < 2) return false;
  for (let d = 2; d*d <= n; ++d) if (n%d === 0) return false;
  return true;
}
function bigintGcd(a, b) {
  while (b !== 0n) [a,b] = [b,a%b];
  return a;
}
function universe(B) {
  let rows = [[1n,1n]];
  for (let q = 2; q <= B; ++q) if (prime(q))
    rows = rows.concat(rows.map(([m,f]) => [m*BigInt(q),f*BigInt(q-1)]));
  return rows;
}
function direct(Q,B,K) {
  const full = universe(B), H=BigInt(Q)**2n;
  const keys=[];
  for (let p=Q; p<=Math.floor(5*Q/4); ++p) if (prime(p)) {
    for (const [m,phi] of full) {
      const g = bigintGcd(m,phi), k = (4n*phi-3n*m)/g;
      if (k<1n || k>BigInt(K) || k%2n!==1n) continue;
      const den = 4n*m*BigInt(p), num = H*(4n*phi*BigInt(p-1)-3n*m*BigInt(p));
      if (num < -4n*den || num >= 4n*den) continue;
      let j = -4n;
      while (num >= (j+1n)*den) ++j;
      keys.push([p,String(m),Number(k),Number(j)].join('/'));
    }
  }
  return keys.sort();
}
function verify() {
  const cases=[];
  for (const [Q,B] of [[64,29],[100,31],[250,37],[256,37],[625,37],[1200,37],
                        [2401,37],[4096,31]]) {
    const ks=Array.from({length:16},(_,i)=>2*i+1);
    const directKeys=direct(Q,B,31);
    const reversed=enumerate(Q,ks).hits.filter(h=>h.factors[0]<=B)
      .map(h=>[h.p,h.m,h.k,h.j].join('/')).sort();
    if (JSON.stringify(reversed)!==JSON.stringify(directKeys))
      throw Error('forward/reverse mismatch at '+Q+','+B);
    cases.push({Q,B,subsets:universe(B).length,hits:directKeys.length});
  }
  const primes = makePrimes(10000);
  let recovered = 0;
  let supports = [[]];
  for (let q=5;q<=29;++q) if(prime(q))
    supports = supports.concat(supports.map(s=>[...s,q]));
  for (const factors of supports) {
    const m=factors.reduce((a,p)=>a*BigInt(p),1n), f=factors.reduce((a,p)=>a*BigInt(p-1),1n);
    const g=bigintGcd(m,f), c=Number(f/g), d=Number(m/g);
    const got=invertEuler(c,d,30,primes);
    if (JSON.stringify(got)!==JSON.stringify([...factors].reverse()))
      throw Error('reverse failed on exact support '+factors);
    ++recovered;
  }
  return {directComparisons:cases,recoveredSupports:recovered};
}
if (require.main===module) console.log(JSON.stringify(verify(),null,2));
module.exports={verify};
