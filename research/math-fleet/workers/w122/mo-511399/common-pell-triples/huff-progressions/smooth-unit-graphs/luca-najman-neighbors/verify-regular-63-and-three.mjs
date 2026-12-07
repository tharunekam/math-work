import assert from 'node:assert/strict';
import fs from 'node:fs';
import {boundedCoefficientSearch,completeRoots} from './verify-consecutive-97.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function regularGapProjection(entries,primes) {
 const groups=new Map();
 for(const row of entries){const [q,p]=row;if(BigInt(p)<=BigInt(q))continue;if(!groups.has(+q))groups.set(+q,[]);groups.get(+q).push(BigInt(p));}
 const P=primes.map(BigInt),result=[];
 function rt(n){if(n<2n)return n;let v=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const u=(v+n/v)/2n;if(u>=v)return v;v=u;}}
 for(let gap=1;gap<=63;gap++) {
  const delta=BigInt(gap),pools=new Map();let divisors=0,heights=0,tests=0;
  for(const [q,values] of groups){if(gap%q)continue;for(const p of values){
    const M=p*(delta/BigInt(q)),ds=[1n];let rem=M;
    for(const f of P){const old=ds.length;let pow=1n;while(rem%f===0n){rem/=f;pow*=f;for(let i=0;i<old;i++)ds.push(ds[i]*pow);}}
    if(rem!==1n)throw Error('unexpected source factor');
    for(const a of ds){divisors++;const b=a+delta;if((M+delta)%b)continue;
      const bx=M/a-1n;if(bx<=0n||bx%b)continue;
      const h=bx/b,U=1n+a*h,V=1n+b*h;if(a*V!==M||b*U!==M+delta)throw Error('ratio identity');
      let n=U*V,d=1n;for(const f of P){let odd=false;while(n%f===0n){odd=!odd;n/=f;}if(odd)d*=f;}if(n!==1n)throw Error('unexpected raw support');
      if(!pools.has(a))pools.set(a,new Map());if(pools.get(a).has(h))throw Error('duplicate height');
      pools.get(a).set(h,d);heights++;
    }
   }}
  const models=[];
  for(const [a,group] of pools){const b=a+delta,rows=[...group].sort(([j],[k])=>j<k?-1:1);
   for(const [h] of rows){const c=a+b+a*b*h,xs=[];for(const [x,d] of rows){tests++;const n=1n+c*x;if(n%d===0n && rt(n/d)**2n===n/d)xs.push(String(x));}
    if(xs.length>=4)models.push({abc:[String(a),String(b),String(c)],xs});}}
  models.sort((a,b)=>{const x=a.abc.map(BigInt),y=b.abc.map(BigInt);for(let j=0;j<3;j++)if(x[j]!==y[j])return x[j]<y[j]?-1:1;return 0;});
  result.push({gap,divisors,pairs:pools.size,heights,tests,models});
 }
 return result;
}

const read=name=>fs.readFileSync(new URL(name,import.meta.url),'utf8');
const receipt=JSON.parse(read('./regular-63-and-three-inputs.json'));
const lines=read('../fifteen-prime-anchor/author-rows-small-summand.txt').trim().split('\n').map(s=>s.trim().split(/\s+/));
assert.equal(lines.length,24391);
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61];
const groups=regularGapProjection(lines,primes);
assert.deepEqual(groups,receipt.regular.groups);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const models=groups.flatMap(row=>row.models);
assert.equal(models.length,receipt.regular.full.length);
for(const [i,row] of models.entries()) {
    const abc=row.abc.map(Number),g=abc.reduce(gcd),info=genericCover(abc.map(x=>x/g));
    const marks=info.marks.filter(z=>BigInt(z[0])%BigInt(g)===0n).map(([x,y])=>[String(BigInt(x)/BigInt(g)),y]);
    assert.deepEqual({abc,info,marks},receipt.regular.full[i]);
}
const anchor=JSON.parse(read('../fifteen-prime-anchor/fifteen-prime-anchor-certificate.json'));
const pool=[['1',anchor.heights.map(r=>r.map(String))]];
const lo=boundedCoefficientSearch(pool,10n**12n,3,completeRoots);
const hi=boundedCoefficientSearch(pool,10n**14n,3,completeRoots,10n**12n);
assert.deepEqual(lo,receipt.bounded.lo);
assert.deepEqual(hi,receipt.bounded.hi);
const coefficients=lo.models.concat(hi.models).map(r=>Number(r.abc[2])).sort((a,b)=>a-b);
assert.equal(coefficients.length,receipt.bounded.full.length);
for(const [i,c] of coefficients.entries())assert.deepEqual(genericCover([1,2,c]),receipt.bounded.full[i]);
console.log(JSON.stringify({coefficientGaps:groups.length,regularModels:models.length,threeSupportedCoefficients:coefficients}));
