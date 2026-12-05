import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

function calculate(c, m, r) {
  const P = c.base.period;
  const T = 604800;
  const base = new Uint8Array(P).fill(1);
  let product = 1n;
  function gcd(a,b) {
    while (b !== 0n) [a,b] = [b,a%b];
    return a < 0n ? -a : a;
  }
  function intersect(mask,q,rq) {
    if (q <= 1n || m%q !== 0n || r%q !== rq) throw Error('CRT coordinate mismatch');
    product *= q;
    let a=0n, b=1n;
    for (let j=0; j<mask.length; j++) {
      if (mask[j] && gcd(a-rq,q) !== 1n) mask[j]=0;
      const next=a+b;
      a=b;
      b=next>=q ? next-q : next;
    }
    if (a!==0n || b!==1n) throw Error('Fibonacci pair does not return');
  }
  const count=mask=>mask.reduce((a,b)=>a+b,0);
  intersect(base,2n,BigInt(c.base.parity));
  for (const [q,rq] of c.base.residues) intersect(base,BigInt(q),BigInt(rq));
  const alive=Uint8Array.from({length:T},(_,j)=>base[j%P]);
  const groups=[];
  for (const group of c.groups) {
    const L=P*group.k;
    if (T%L !== 0) throw Error('period mismatch');
    const local=Uint8Array.from({length:L},(_,j)=>base[j%P]);
    for (const {modulus,residue} of group.moduli) intersect(local,BigInt(modulus),BigInt(residue));
    for (let j=0;j<T;j++) if (!local[j%L]) alive[j]=0;
    groups.push({k:group.k,local:count(local),global:count(alive)});
  }
  if (product !== m) throw Error('moduli do not multiply to the original M');
  const S=count(alive);
  const common=Number(gcd(BigInt(S),BigInt(T)));
  const seeds=Array.from(alive.slice(0,90),(v,i)=>v?i:null).filter(i=>i!==null && i>=2);
  if (seeds[0]!==15 || gcd(r-610n,m)!==1n) throw Error('unexpected first seed');
  return {modulus_bits:m.toString(2).length,period:T,survivors:S,
    fraction:[S/common,T/common],base_period:P,base_survivors:count(base),groups,
    seeds_from_2_through_89:seeds,seed_fibonacci:610,seed_gcd:1};
}

function readPinned(path,expected) {
  const b=readFileSync(new URL(path,import.meta.url));
  const sha=createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
  if (sha!==expected) throw Error('source hash mismatch for '+path);
  return b.toString('utf8');
}

const certificate=JSON.parse(readPinned('./positive.json','ac3463951466c1d54d126f43e55c176d021fe7bd'));
const lean=readPinned('../../../review/kernel-47449013231/artifact/W39FiveRowsData.lean','7dbb6052df1d944841fcd552619e7f5fb52246f7');
function literal(key) {
  const matches=[...lean.matchAll(new RegExp('^abbrev '+key+' : ℕ := ([0-9]+)$','gm'))];
  if (matches.length!==1) throw Error('missing unique declaration '+key);
  return BigInt(matches[0][1]);
}
console.log(JSON.stringify(calculate(certificate,literal('M'),literal('R')),null,2));
