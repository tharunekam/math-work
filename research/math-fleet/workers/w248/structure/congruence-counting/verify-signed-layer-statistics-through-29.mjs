import {readFileSync} from 'node:fs';
import {weightedSignedLayers} from './signed-layer-moment-corrections.mjs';
const read=f=>JSON.parse(readFileSync(new URL('./'+f,import.meta.url),'utf8')),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const shards=["signed-moments-r29-levels-1341-1440.json","signed-moments-r29-levels-1441-1580.json","signed-moments-r29-levels-1581-1800.json","signed-moments-r29-levels-1801-2300.json","signed-moments-r29-levels-2301-3300.json","signed-moments-r29-levels-3301-5000.json","signed-moments-r29-levels-5001-10232.json"],integral=read('integral-signed-moments-through-29.json'),old=read('signed-moments-through-28-index.json');
function assess(levels,base){
 const [,g,f,m]=base,G=BigInt(g),F=BigInt(f),M=BigInt(m),affected=levels.length;
 const out={affected,last:levels.at(-1).n,firstDeclines:[],secondDeclines:[],meanDeclines:[],squareMeanDeclines:[],varianceDeclines:[],cvIncreases:[],maxFiber:0,maxFiberLevels:[],minRankDelta:[0,0],minFirstDelta:[0,'0'],minSecondDelta:[0,'0'],firstSystoles:{}};
 for(const r of levels){const [h,k,w,v]=r.delta.at(-1);if(h!==29||k>=0)throw Error('affected layer');const p=G+BigInt(k),z=F+BigInt(w),s=M+BigInt(v),n=r.n;
  if(z<F)out.firstDeclines.push(n);if(s<M)out.secondDeclines.push(n);
  for(const [a,b,key] of [[z*G,F*p,'meanDeclines'],[s*G,M*p,'squareMeanDeclines'],[(s*p-z*z)*G*G,(M*G-F*F)*p*p,'varianceDeclines']]){
    if(a===b)throw Error('unexpected normalized tie');if(a<b)out[key].push(n);}
  if(s*p*F*F===M*G*z*z)throw Error('coefficient tie');if(s*p*F*F>M*G*z*z)out.cvIncreases.push(n);
  if(r.largest>out.maxFiber){out.maxFiber=r.largest;out.maxFiberLevels=[];}if(r.largest===out.maxFiber)out.maxFiberLevels.push(n);
  if(k<out.minRankDelta[1])out.minRankDelta=[n,k];if(BigInt(w)<BigInt(out.minFirstDelta[1]))out.minFirstDelta=[n,w];if(BigInt(v)<BigInt(out.minSecondDelta[1]))out.minSecondDelta=[n,v];
  const a=r.delta[0],syst=2*a[0]-(BigInt(a[2])<0n?1:0);out.firstSystoles[syst]=(out.firstSystoles[syst]||0)+1;
 }return out;
}
const slices=shards.map(read),levels=slices.flatMap(s=>s.levels),prior=new Map(old.shards.flatMap(read).map(r=>[r.n,r.delta]));
let lo=1341;for(const t of slices){if(t.K!==29||t.lo!==lo||t.stats.rowHeight!==5116||t.stats.projectiveHalfBall!==7049150)throw Error('shard coverage');lo=t.hi+1;
 if(process.argv.includes('--replay')){const q=weightedSignedLayers(29,t.lo,t.hi);if(!eq(q.levels,t.levels)||!eq(q.stats,t.stats)||q.distinctIntegralEndpoints!==t.distinctIntegralEndpoints)throw Error('shard replay');}}
if(lo!==10233||levels.length!==2479||levels.at(-1).n!==5476)throw Error('level coverage');
for(let i=0;i<levels.length;i++){const r=levels[i];if(i&&r.n<=levels[i-1].n||!eq(r.delta.filter(x=>x[0]<=28),prior.get(r.n)||[]))throw Error('radius-28 overlap');prior.delete(r.n);}
if(prior.size)throw Error('missing older levels');
const out=assess(levels,integral.rows[29]);console.log(JSON.stringify(out));
