import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fourMarkScan, halfShiftScan } from './pronic-family-search.mjs';
import { indexConditions, indexBand } from './pronic-index-band.mjs';
const receipt=JSON.parse(readFileSync(new URL('./pronic-spectrum.json',import.meta.url),'utf8'));

function independentSmallIndices(t,sign,height,stop){
  const A=BigInt(t-1),B=BigInt(4*t),R=BigInt(2*t-1);
  let P=1n,Q=BigInt(sign);const answer={};
  const moduli=[64n,63n,65n,11n,17n];
  const squares=moduli.map(m=>new Set(Array.from({length:Number(m)},(_,i)=>BigInt(i*i)%m)));
  for(let j=1;j<=stop;j++){
    [P,Q]=[R*P+A*Q,B*P+R*Q];
    const u=(P*P-1n)/A,w=R*u+P*Q,C=A+B+B*w;
    const tests=moduli.map((m,i)=>Array.from({length:Number(m)},(_,i0)=>{
      const x=BigInt(i0);return squares[i].has((1n+A*x)*(1n+B*x)*(1n+C*x)%m);
    }));
    for(let x=2;x<=height;x++){
      if(!tests.every((pass,i)=>pass[x%pass.length])) continue;
      const z=BigInt(x),F=(1n+A*z)*(1n+B*z)*(1n+C*z);
      let q=1n<<BigInt(Math.ceil(F.toString(2).length/2));
      for(;;){const next=(q+F/q)>>1n;if(next>=q)break;q=next;}
      if(q*q===F)(answer[j]??=[]).push(x);
    }
  }
  return answer;
}
for(const row of receipt.fixedWindows){
  assert.deepEqual(fourMarkScan(row.start,row.end,row.periods,row.height),row);
}
for(const row of receipt.halfIndexWindows){
  assert.deepEqual(halfShiftScan(row.start,row.end,row.periods,row.radius),row);
}
for(const row of receipt.bands){
  const context=indexConditions(row.t,row.sign,65000,650);
  let work=0,peak=0,last=0;const positive={};
  for(let x=2;x<=65536;x++){
    const result=indexBand(context,x);
    work+=result.work;peak=Math.max(peak,result.peak);last=Math.max(last,result.at);
    for(const j of result.exact)if(j>0)(positive[j]??=[]).push(x);
  }
  assert.deepEqual({t:row.t,sign:row.sign,inputs:65535,work,peak,last,positive,unresolved:[]},row);
  assert.deepEqual(independentSmallIndices(row.t,row.sign,65536,12),positive);
}
console.log('Verified 24,792 primitive models and four complete input bands.');