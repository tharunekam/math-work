import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,modPow} from '../five-mark-1-2-53/split-descent.mjs';
import {makeCurve,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';
const data=JSON.parse(readFileSync(new URL('twist-signs.json',import.meta.url),'utf8'));
const rows=data.shapes,expected=JSON.parse(readFileSync(new URL('../all-five-twist-pools/twist-inputs.json',import.meta.url),'utf8')).shapes;
assert.deepEqual(rows.map(s=>[s.p,s.q,s.abc]),expected.map(s=>[s.p,s.q,s.abc]));
const P=[...new Set(rows.flatMap(s=>s.primes.filter(p=>p>2)))].sort((a,b)=>a-b);
assert.deepEqual(P,data.oddPrimes);assert.equal(P.length,33);
const A=rows.map((c,k)=>{
 const cfg={...c,gens:[]},{roots,sqrt,gcd}=makeCurve(cfg),[,p,q]=roots;
 assert.equal(gcd(p,q),1n);
 for(const l of cfg.primes){assert.ok(l>=2);for(let j=2;j*j<=l;j++)assert.ok(l%j!==0);}
 for(const n of [p,q,q-p]){let a=n;for(const l of cfg.primes.map(BigInt))while(a%l===0n)a/=l;assert.equal(a,1n);}
 for(const l of cfg.primes)assert.ok(l===2||(p*q*(q-p))%BigInt(l)===0n);
 assert.deepEqual(isogenyChecks(cfg).oddIsogenies,c.odd);assert.ok(c.ok);
 for(const n of [p*q,q*(q-p)])assert.notEqual(sqrt(n)**2n,n);
 const parity=selmer(cfg).rankBound%2;assert.equal(parity,data.baseParity[k]);
 const d=BigInt(data.seed);let sign=parity;for(const l of c.primes.filter(l=>l>2).map(BigInt)){
  const v=modPow(d,(l-1n)/2n,l);assert.ok(v===1n||v===l-1n);if(v!==1n)sign^=1;
 }
 assert.equal(sign,0);
 const other=selmer({p:c.p*data.seed,q:c.q*data.seed,primes:[...c.primes,data.seed].sort((a,b)=>a-b)});
 assert.equal(other.rankBound,data.seedRankBounds[k]);assert.equal(other.rankBound%2,0);
 return P.map(l=>Number(c.primes.includes(l)));
});
const M=8n*P.reduce((a,b)=>a*BigInt(b),1n);assert.equal(String(M),data.modulus);
assert.equal(data.seed%8,1);for(let i=2;i*i<=data.seed;i++)assert.ok(data.seed%i!==0);
let rank=0;const piv=[];
for(let j=0;j<P.length&&rank<A.length;j++){
 const k=A.findIndex((r,i)=>i>=rank&&r[j]);if(k<0)continue;[A[rank],A[k]]=[A[k],A[rank]];
 for(let i=0;i<A.length;i++)if(i!==rank&&A[i][j])for(let t=0;t<P.length;t++)A[i][t]^=A[rank][t];
 piv.push(P[j]);rank++;
}
assert.equal(rank,11);assert.deepEqual(piv,data.pivots);
console.log(JSON.stringify({rank,independentSigns:2**rank,allEvenResidue:data.seed,modulus:data.modulus}));
