'use strict';
// Run with Node and compare stdout to the companion JSON receipt.
const small = [3, 5], early = [17, 19, 23, 29];
const late = [1009, 1013, 1019, 1021], exterior = [1031, 1033], k = 3;
const primes = [...small, ...early, ...late, ...exterior], band = [...early, ...late];
const prod = xs => xs.reduce((a, p) => a * BigInt(p), 1n);
const bit = (m, i) => (m >> i) & 1;
const ones = m => m === 0 ? 0 : 1 + ones(m & (m - 1));
function choose(n, r) {
  if (r < 0 || r > n) return 0n;
  let b = 1n;
  for (let i=0; i<r; ++i) b = b * BigInt(n-i) / BigInt(i+1);
  return b;
}
function table(ps) {
  return Array.from({ length: 2 ** ps.length }, (_, m) => {
    let w=1n, num=1n, den=1n;
    ps.forEach((p,i) => {
      if (bit(m,i)) { num *= BigInt(p-1); den *= BigInt(p); }
      else w *= BigInt(p-1);
    });
    return {w,num,den};
  });
}
function eq(a,b,msg) { if (a!==b) throw Error(msg+' '+a+' vs '+b); }
const all=table(primes), pre=table([...small,...early]), er=table(early), lo=table(small);
const lt=table([...late,...exterior]), bd=prod(band), ld=prod(late);
const direct=Array(all.length).fill(0n), ker=Array.from({length:k+1},()=>Array(lt.length).fill(0n));
// Explicit forcing experiments. A forced bit is unioned with an independent ordinary word.
for(let s=0;s<2**band.length;s++) {
  if(ones(s)!==k) continue;
  const v=prod(band.filter((_,i)=>bit(s,i))), weight=bd/v;
  for(let w=0;w<all.length;w++) direct[w|(s<<small.length)]+=weight*all[w].w;
}
for(let s=0;s<2**late.length;s++) {
  const r=ones(s); if(r>k) continue;
  const weight=ld/prod(late.filter((_,i)=>bit(s,i)));
  for(let w=0;w<lt.length;w++) ker[r][w|s]+=weight*lt[w].w;
}
const rankKer=er.map((_,a)=>lt.map((_,t)=>ker.reduce((sum,kr,r)=>sum+choose(ones(a),k-r)*kr[t],0n)));
const earlyLate=er.map(()=>lt.map(()=>0n));
for(let m=0;m<all.length;m++) {
  const a=(m>>2)&15,t=m>>6,v=m&3;
  eq(direct[m],bd*all[m].w*choose(ones((m>>2)&255),k),'whole-word factorial tilt');
  eq(ld*direct[m],bd*lo[v].w*er[a].w*rankKer[a][t],'hidden-label rank kernel');
  earlyLate[a][t]+=direct[m];
}
let rankPairs=0;
for(let a=0;a<16;a++) for(let b=a+1;b<16;b++) if(ones(a)===ones(b)) {
  const sa=earlyLate[a].reduce((x,y)=>x+y,0n),sb=earlyLate[b].reduce((x,y)=>x+y,0n);
  for(let t=0;t<lt.length;t++) eq(earlyLate[a][t]*sb,earlyLate[b][t]*sa,'conditional same-rank tails');
  rankPairs++;
}
const scale=10000n,h=2n,delta=100n;
if(![...late,...exterior].every(p=>p>1000) || 6n*scale>1000n*delta) throw Error('tail cap');
// Centre windows taken from known full-ratio labels, plus all integers spaced by 61.
const xs=new Set();
for(let m=0;m<all.length;m+=53) xs.add(Number(scale*all[m].num/all[m].den)-3);
for(let x=4000;x<10000;x+=61) xs.add(x);
xs.add(9998); xs.add(9996); // The empty-word fraction 1 is an exact fine endpoint.
let hitWindows=0,coarseWindows=0,compatibleTests=0,endpointEqualities=0;
let weightedFineChecksum=0n,weightedCoarseChecksum=0n;
for(const xx of xs) {
  const x=BigInt(xx), l=x+h, r=x+2n*h, upper=r+delta;
  const inFine=(num,den)=>l*den<scale*num && scale*num<r*den;
  const inCoarse=(num,den)=>l*den<scale*num && scale*num<=upper*den;
  const found=Array(16).fill(-1);
  pre.forEach((p,m)=>{
    if(!inCoarse(p.num,p.den)) return;
    const a=m>>2,v=m&3;
    if(found[a]!==-1) throw Error('small prefix collision');
    found[a]=v; compatibleTests++;
  });
  const fine=er.map(()=>0n), coarse=er.map(()=>0n);
  for(let m=0;m<all.length;m++) {
    const a=(m>>2)&15, v=m&3, p=pre[m&63],f=all[m];
    if(scale*f.num===l*f.den || scale*f.num===r*f.den) endpointEqualities++;
    if(inFine(f.num,f.den)) { fine[a]+=direct[m]; eq(found[a],v,'coarse recovery on fine hit'); }
    if(inCoarse(p.num,p.den)) coarse[a]+=direct[m];
  }
  for(let a=0;a<16;a++) {
    let predictedFine=0n,predictedCoarse=0n;
    const v=found[a];
    if(v>=0) {
      const p=pre[4*a+v];
      for(let t=0;t<lt.length;t++) {
        const w=bd*er[a].w*lo[v].w*rankKer[a][t];
        predictedCoarse+=w;
        if(inFine(p.num*lt[t].num,p.den*lt[t].den)) predictedFine+=w;
      }
    }
    eq(predictedFine,ld*fine[a],'localized kernel formula for actual fine interval');
    eq(predictedCoarse,ld*coarse[a],'coarse prior');
  }
  const f=fine.reduce((a,b)=>a+b,0n),c=coarse.reduce((a,b)=>a+b,0n);
  if(f>0n) hitWindows++;
  if(c>0n) coarseWindows++;
  weightedFineChecksum+=(x+1n)*f; weightedCoarseChecksum+=(x+1n)*c;
}
if(hitWindows<20 || compatibleTests<100 || endpointEqualities===0) throw Error('weak coverage');
const J=t=>t*Math.log(t)-(t-.4)*Math.log(t-.4)-.4;
const alpha=J(.96/Math.log(2))/2;
globalThis.receipt={wordCount:all.length,forcedSubsets:Number(choose(band.length,k)),
  commonKernelRankPairs:rankPairs,lateWords:lt.length,windows:xs.size,hitWindows,coarseWindows,
  compatibleTests,endpointEqualities,weightedFineChecksum:String(weightedFineChecksum),
  weightedCoarseChecksum:String(weightedCoarseChecksum),coarseExponent:alpha.toFixed(10),
  residualExponent:(J(1.4)-alpha).toFixed(10)};
console.log(JSON.stringify(globalThis.receipt,null,2));
