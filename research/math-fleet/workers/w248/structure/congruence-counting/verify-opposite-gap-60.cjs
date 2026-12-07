'use strict';
const fs=require('node:fs'),path=require('node:path');
const {readCirclePacket}=require('./read-mixed-circle-census.cjs'),{circleGuarantee,monotoneFrame}=require('./mixed-terminal-circle-guarantees.cjs');
function height(K){
 let H=1;function add(r,a,b){if(r<=K)H=Math.max(H,Math.abs(a),Math.abs(b));}
 function walk(a,b,r,s){if(r>=K)return;const x=b+s*a;add(r+1,a,x);add(r+2,x,-a);walk(a,x,r+1,s);
  if(r+2>K)return;const t=-a+s*x;add(r+2,t,-x);add(r+3,x,t);walk(t,-x,r+2,-s);}
 walk(0,1,0,1);walk(0,1,0,-1);return H;
}
function proof(src,dir,extraLabels=[]){
 const {smallK}=require(path.join(src,'verify-principal-and-cusp-through-50.cjs')),{frame,check}=require(path.join(src,'euclidean-translation-certificates.cjs'));
 const {levels:first}=readCirclePacket('upper59',dir),extra=new Map();
 for(const label of ['upper59b',...extraLabels]){
  const {levels,meta}=readCirclePacket(label,dir);
  for(const [n,r]of levels){const old=first.get(n);if(!old||old.some((v,e)=>v>=0?r[e]!==v:r[e]>=0&&r[e]<=60))throw Error('original mixed height agreement');extra.set(n,{r,L:2*meta.K});}
 }
 const frames=JSON.parse(fs.readFileSync(path.join(dir,'odd-gap59-upper-euclidean-frames.json')));
 const H=[height(29),height(30)],end=H[0]+H[1];
 const totals={exponents:0,sameOrAdjacentPairs:0,shortPairs:0,at60:{levels:0,pairs:0},atFinal:{levels:0,pairs:0}};
 const bounds=[];
 if(H[0]!==5116||H[1]!==6883||frames.length!==2499||first.size!==2499)throw Error('universal midpoint bound');
 for(const [i,[n,b,z,x,e,h,s,t]]of frames.entries()){
  if(n!==7003+2*i||n>end||!first.has(n))throw Error('upper modulus coverage');
  const f=frame(n,z,x),u=(f.b%n+n)%n;if(e!==Math.min(u,n-u)||s!==(u===e?1:-1)||f.cost!==h||h>e||b!==Math.ceil((e+h)/2)||h+Math.abs(t)>b)throw Error('upper frame');check(n,s*b,z,x,t,h+Math.abs(t));
  const r=first.get(n),R=extra.get(n)||{r,L:60},cut=monotoneFrame(r),cut2=Math.min(cut,monotoneFrame(R.r)),cache=new Map(),later=new Map(),ks=[];
  for(let k=0;k<b;k++)if(!smallK(n,k).diameterTooLarge)ks.push(k);
  totals.exponents+=ks.length;const ksSet=new Set(ks);
  function options(k,ring,L,cutoff,memo){if(!memo.has(k)){const v=k>=cutoff?{}:circleGuarantee(n,k,ring,L);
   memo.set(k,new Map((v.options||[]).filter(d=>d.guarantee!==undefined).map(d=>[d.D,d.guarantee])));}return memo.get(k);}
  function pair(k,j,ring,L,cutoff,memo){
   const a=options(k,ring,L,cutoff,memo),b=options(j,ring,L,cutoff,memo);let v=Infinity;
   for(const [D,g]of a)if(b.has(D))v=Math.min(v,Math.max(g,b.get(D)));return v;
  }
  let least=Infinity,cost60=0,costFinal=0,example=null;
  for(const k of ks)for(const j of [k,k+1])if(ksSet.has(j)){
   totals.sameOrAdjacentPairs++;if(k+j<=59||2*(k+j)>=n)throw Error('centered displacement');
   if(r[k+j]<0||r[k+j]>59)continue;totals.shortPairs++;
   const v=pair(k,j,r,60,cut,cache),w=pair(k,j,R.r,R.L,cut2,later);
   if(w<v)throw Error('weaker evidence at larger cutoff');if(v<200)cost60++;if(w<200)costFinal++;
   if(w<least){least=w;example=[k,j,r[k+j],R.L];}
  }
  if(cost60){totals.at60.levels++;totals.at60.pairs+=cost60;}
  if(costFinal){totals.atFinal.levels++;totals.atFinal.pairs+=costFinal;}
  if(least!==Infinity)bounds.push({n,guarantee:least,example});
 }
 bounds.sort((a,b)=>a.guarantee-b.guarantee||a.n-b.n);
 if(totals.exponents!==156148||totals.sameOrAdjacentPairs!==309797||totals.shortPairs!==7112||totals.at60.levels!==113||totals.at60.pairs!==134||totals.atFinal.pairs)throw Error('incomplete opposite-pair elimination');
 let chain=Infinity;for(let L=60;L<=100;L++){const h=Math.max(0,1+Math.floor((73-L)/4));chain=Math.min(chain,4+2*Math.ceil(3*L/2)+4*h);}
 if(chain!==200)throw Error('protected chain');
 return {halfHeights:H,lastPossibleLevel:end,levels:frames.length,totals,upperRangeGuarantee:bounds[0]?.guarantee??null,lowest:bounds.slice(0,20),minimumProtectedChain:chain};
}
module.exports={proof};
if(require.main===module){const dir=process.env.W248_PACKET_DIR||__dirname,src=process.env.W248_SOURCE_DIR||__dirname;const z=proof(src,dir);
 const saved=JSON.parse(fs.readFileSync(path.join(dir,'opposite-gap-60-result.json')));if(JSON.stringify(saved)!==JSON.stringify(z))throw Error('opposite separation summary');console.log(JSON.stringify(z));}
