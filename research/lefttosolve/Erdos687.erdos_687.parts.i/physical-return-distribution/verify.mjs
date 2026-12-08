import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

function numericalReturnLaw(data) {
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function crt(fixed){let x=0n,m=1n;for(const [q,r] of fixed){const p=BigInt(q);while(x%p!==BigInt(r))x+=m;m*=p;}return{x,m};}
 const [lowA,lowB]=data[24].cylinders.map(c=>crt(c.fixed)).sort((a,b)=>a.x<b.x?-1:1);
 const P=lowA.m,a=lowA.x,width=lowB.x-a,other=P-width;
 if(lowB.m!==P)throw Error('unequal rank-24 periods');
 const R=BigInt(data[27].period), period=P/gcd(P,R)*R, repeats=Number(period/P);
 const stop=a+period, start=[],moduli=[];
 for(const c of data[27].cylinders){let {x,m}=crt(c.fixed);x=a+((x-a)%m+m)%m;start.push(x);moduli.push(m);}
 const freq=new Map([[width,repeats],[other,repeats]]);
 function add(value,n=1){freq.set(value,(freq.get(value)||0)+n);}
 let lastLeft=-1n,lastRight=-1n,lastPoint=-1n,points=0,occupied=0,multi=0,curCount=0,maxGroup=0;
 while(true){
   let next=start[0];for(let i=1;i<start.length;i++)if(start[i]<next)next=start[i];
   if(next>=stop)break;
   for(let i=0;i<start.length;i++)if(start[i]===next)start[i]+=moduli[i];
   const r=(next-a)%P;const left=next-r+(r<width?0n:width);const right=left+(r<width?width:other);
   if(next===left)throw Error('rank overlap at a start');
   if(left!==lastLeft){
      if(lastPoint>=0n){add(lastRight-lastPoint);if(curCount>1)multi++;maxGroup=Math.max(maxGroup,curCount);}
      curCount=0;occupied++;add(right-left,-1);lastLeft=left;lastRight=right;lastPoint=left;
   }
   add(next-lastPoint);lastPoint=next;points++;curCount++;
 }
 if(lastPoint>=0n){add(lastRight-lastPoint);if(curCount>1)multi++;maxGroup=Math.max(maxGroup,curCount);}
 const count=2*repeats+points;
 if(BigInt(points)*BigInt(data[27].density[1])!==period*BigInt(data[27].density[0]))throw Error('wrong rank 27 start count');
 const table=[...freq.entries()].filter(x=>x[1]>0).sort((a,b)=>a[0]<b[0]?-1:1);
 if(table.reduce((s,r)=>s+r[1],0)!==count||table.reduce((s,r)=>s+r[0]*BigInt(r[1]),0n)!==period)throw Error('total length or count failed');
 const atoms = [width,other].map(x => ({x:String(x), n:freq.get(x),weighted:String(x*BigInt(freq.get(x)))}));
 const M=BigInt("1442144124528582110071725268980");
 const deviations=new Map();
 for(const [x,n]of table){const z=x>=M?x-M:M-x;deviations.set(z,(deviations.get(z)||0)+n);}
 const devTable=[...deviations].sort((a,b)=>a[0]<b[0]?-1:1);let dc=0;let mad=null;
 for(const [z,n]of devTable){if(2*dc<count&&2*(dc+n)>=count){mad={x:String(z),n,before:2*dc-count,at:2*(dc+n)-count};break;}dc+=n;}
 let squares=0n;for(const [x,n]of table)squares+=x*x*BigInt(n);
 let run=0,candidates=[];for(const [x,n]of table){const old=run;run+=n;if(2*old-count<20&&2*run-count>-20)candidates.push({x:String(x),n,before:2*old-count,at:2*run-count});}
 return {period:String(period),baseRepetitions:repeats,rank27Points:points,rank24And27Returns:count,distinctLengths:table.length,splitIntervals:occupied,multipleHigherStarts:multi,largestCluster:maxGroup,medianWindow:candidates,atoms,mad,squares:String(squares)};
}

function checkMedianBySorting(data,threshold) {
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function inv(x,m){let a=x,b=m,u=1n,v=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}return (u%m+m)%m;}
 function congruence(f){const m=f.reduce((u,[p])=>u*BigInt(p),1n);let a=0n;
    for(const [p,r]of f){let q=BigInt(p),e=m/q;a+=BigInt(r)*e*inv(e%q,q);}return [a%m,m];}
 const small=data[24].cylinders.map(c=>congruence(c.fixed)).sort((x,y)=>x[0]<y[0]?-1:1);
 const [a,P]=small[0],[b]=small[1], widths=[b-a,P+a-b];
 const rows=data[27].cylinders.map(c=>congruence(c.fixed));const Q=BigInt(data[27].period);
 if(Q%P)throw Error('expected rank-24 period divisor');
 const W=rows.map(r=>r[1]).reduce(gcd);
 const residues=[...new Set(rows.map(r=>r[0]%W))].sort((x,y)=>x<y?-1:1);
 const K=residues.length;
 if(Q/W*BigInt(K)>BigInt(Number.MAX_SAFE_INTEGER))throw Error('unsafe numeric sort key');
 const rawLength=rows.reduce((s,[x,m])=>s+Number(Q/m),0);
 const keys=new Float64Array(rawLength);let nn=0;
 for(const [x,m] of rows){
    const startKey=Number(x/W)*K+residues.indexOf(x%W),step=Number(m/W)*K, count=Number(Q/m);
    for(let i=0;i<count;i++)keys[nn++]=startKey+i*step;
 }
 keys.sort();
 let unique=0;
 for(let i=0;i<keys.length;i++)if(!unique||keys[i]!==keys[unique-1])keys[unique++]=keys[i];
 const val=index=>{let key=keys[index];return W*BigInt(Math.floor(key/K))+residues[key%K];};
 const N=2*Number(Q/P)+unique;let below=0,at=0,shortCount=0,longCount=0,absBelow=0,absAt=0;const absoluteThreshold=threshold-widths[0];let squares=0n;
 function add(z,f=1){
   if(z<threshold)below+=f;if(z<=threshold)at+=f;
   if(z===widths[0])shortCount+=f;if(z===widths[1])longCount+=f;
   const dz=z>=threshold?z-threshold:threshold-z;
   if(dz<absoluteThreshold)absBelow+=f;if(dz<=absoluteThreshold)absAt+=f;
   squares+=BigInt(f)*z*z;
 }
 for(const w of widths)add(w,Number(Q/P));
 let previous=val(unique-1)-Q, curr=val(0);
 for(let i=0;i<unique;i++){
   const next=i+1<unique?val(i+1):val(0)+Q;
   const r=curr%P, start=curr-r;
   let left,right;
   if(r<a){left=start+b-P;right=start+a;}else if(r<b){left=start+a;right=start+b;}else{left=start+b;right=start+a+P;}
   if(!(previous<curr&&curr<next&&left<curr&&curr<right))throw Error('coincident or misordered anchor');
   add(curr-(previous>left?previous:left));
   if(next>=right){add(right-curr);add(right-left,-1);}
   previous=curr;curr=next;
 }
 return {rawKeys:rawLength,uniqueRank27Positions:unique,rotatingResidues:K,n:N,below,at,marginBefore:2*below-N,marginAt:2*at-N,shortCount,longCount,squares:String(squares),mad:{x:String(absoluteThreshold),before:2*absBelow-N,at:2*absAt-N}};
}

function higherRate(data,period) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  let n=0n,d=1n;
  for (const [rank,info] of Object.entries(data)) if (Number(rank)>27) {
    const [u,v]=info.density.map(BigInt), num=n*v+period*u*d, den=d*v, g=gcd(num,den);
    n=num/g;d=den/g;
  }
  return {numerator:String(n),denominator:String(d)};
}

const physical=readFileSync(new URL('../rank-maximizer-census/physical-starts.json',import.meta.url));
const trusted=JSON.parse(readFileSync(new URL('median.json',import.meta.url)));
assert.equal(createHash('sha256').update(physical).digest('hex'),trusted.physicalSourceSHA256);
const data=JSON.parse(physical), main=numericalReturnLaw(data), m=BigInt(trusted.median);
const second=checkMedianBySorting(data,m), high=higherRate(data,BigInt(main.period));
assert.deepEqual(main,trusted.progressionMerge);
assert.deepEqual(second,trusted.independentIntegerSort);
assert.deepEqual(high,trusted.higherRankMeanPerPeriod);
const a=BigInt(high.numerator),b=BigInt(high.denominator);
assert.ok(BigInt(second.marginBefore)*b+3n*a<0n);
assert.ok(BigInt(second.marginAt)*b-a>0n);
assert.ok(BigInt(second.mad.before)*b+3n*a<0n);
assert.ok(BigInt(second.mad.at)*b-3n*a>0n);
const fullReturns=BigInt(main.rank24And27Returns)*b+a;
assert.ok(2n*a*10n**12n<192n*fullReturns);
const Q=BigInt(main.period), g=BigInt(main.atoms[1].x), long=BigInt(main.atoms[1].n);
assert.ok((long*b-a)*g*10n**10n>9715706837n*Q*b);
assert.ok(long*g*10n**10n<9715706840n*Q);
assert.equal(second.longCount,main.atoms[1].n);
assert.equal(second.shortCount,main.atoms[0].n);
assert.equal(second.squares,main.squares);
console.log(JSON.stringify({median:String(m),baseSpacings:second.n,distinctBaseLengths:main.distinctLengths,marginStrictlyBelow:second.marginBefore,marginAt:second.marginAt,higherRankMean:high}));
