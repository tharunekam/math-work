// node rational-output-wieferich-487.mjs
import { scale, forbidden, gcd, candidateDenominators } from "./rational-output-denominator-grid.mjs";

function offsetAllowed(m) {
  const events=new Int32Array(scale+1);
  for(const h of forbidden){let l=m*h%scale,hi=l+m;if(hi<=scale){events[l]++;events[hi]--}else{events[l]++;events[scale]--;events[0]++;events[hi-scale]--}}
  const good=new Uint8Array(scale);let active=0;for(let i=0;i<scale;i++){active+=events[i];good[i]=Number(active===0)}
  // Every infinite periodic offset gives a recurrent path in the overlap
  // graph. Removing vertices lacking an entering/leaving edge is safe.
  const ins=new Int32Array(100000),outs=new Int32Array(100000);
  for(let w=0;w<scale;w++)if(good[w]){outs[Math.floor(w/10)]++;ins[w%100000]++}
  const vertices=new Uint8Array(100000).fill(1);const gone=[];
  for(let i=0;i<100000;i++)if(!ins[i]||!outs[i]){vertices[i]=0;gone.push(i)}
  for(let k=0;k<gone.length;k++){const v=gone[k];for(let digit=0;digit<10;digit++){let w=v*10+digit,z=w%100000;if(good[w]&&vertices[z]&&--ins[z]===0){vertices[z]=0;gone.push(z)}w=digit*100000+v;z=Math.floor(w/10);if(good[w]&&vertices[z]&&--outs[z]===0){vertices[z]=0;gone.push(z)}}}
  for(let w=0;w<scale;w++)if(good[w]&&(!vertices[Math.floor(w/10)]||!vertices[w%100000]))good[w]=0;
  return good;
}
function testDen(q,m,good) {
  const N=q*q/m;
  if (!Number.isInteger(N) || N * scale >= 2 ** 52) throw new Error("unexpected arithmetic size");
  let tested=0,longCandidates=0, viable=[];
  for(let w=0;w<scale;w++)if(good[w]) {
    const lo=Math.max(1,Math.ceil(w*N/scale)),hi=Math.ceil((w+1)*N/scale);
    for(let r=lo;r<hi;r++) {
      tested++;let numerator=r*scale, s=numerator-Math.floor(numerator/N)*N;
      let rejected=false;
      for(let j=0;j<12;j++) {
        if(s<r){rejected=true;break}
        numerator=scale*s;const d=Math.floor(numerator/N);
        if(!good[d]){rejected=true;break}
        s=numerator-d*N;
      }
      if(rejected||gcd(r,N)!==1)continue;
      longCandidates++;
      // Every orbit has a least positive representative. A return to a
      // smaller residue discards only a nonminimal starting point.
      s=r;do {
        if(s<r||!good[Math.floor(scale*s/N)]){rejected=true;break}
        s=10*s%N;
      }while(s!==r);
      if(!rejected)viable.push(r);
    }
  }
  return {q,m,N,tested,longCandidates,viable};
}
const candidateGrids=[1,3,7,9,11,13,17,19,21,23,33,91,101];
const recurrentCounts=[], denominatorChecks=[];
for (const m of candidateGrids) {
  const good = offsetAllowed(m);
  const words=[];
  let count=0;
  for(let i=0;i<scale;i++) if(good[i]) { count++; if(count<=2) words.push(i); }
  recurrentCounts.push({m,remainingWords:count,remainingIfAtMostTwo:count<=2?words:[]});
  if(m>13) continue;
  for(const q of candidateDenominators(m,true)) if(q%487===0) {
    const result=testDen(q,m,good);
    if(result.viable.length) throw new Error("an offset orbit survived");
    denominatorChecks.push(result);
  }
}
// Verify which primes through 487 are base-ten Wieferich and their exact
// valuations. Remainders modulo p³ safely distinguish valuation two.
const wieferich=[];
for(let p=3;p<=487;p+=2) {
  if(p===5) continue;
  let prime=true;
  for(let l=3;l*l<=p;l+=2) if(p%l===0) { prime=false; break; }
  if(!prime) continue;
  const P=BigInt(p), modulus=P*P*P;
  let power=1n;
  for(let j=0;j<p-1;j++) power=10n*power%modulus;
  if((power-1n)%(P*P)===0n) {
    if(power===1n) throw new Error("unexpected Wieferich valuation above two");
    wieferich.push({p,fermatResidueModCube:String(power)});
  }
}
console.log(JSON.stringify({recurrentCounts,wieferich,denominatorChecks},null,2));
