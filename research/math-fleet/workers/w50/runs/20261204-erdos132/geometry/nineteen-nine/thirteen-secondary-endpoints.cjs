'use strict';
const {diameterGraphs}=require('../sparse-shell/thirteen-secondary-diameters.js');
const {congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {rangeProp,decide}=require('./branch-endpoints.cjs');

function inducedPalette(n,edgeColors,palette,K=9,minSites=9,minColors=7){
 const coords=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)coords.push([i,j]);
 const bags=[];for(let mask=1;mask<1<<K;mask++){
  if(mask&~palette)continue;
  let rem=palette^mask,count=0;for(;rem;rem&=rem-1)count++;if(count===minColors-1)bags.push(mask);
 }
 function hasCover(adj,k,live){
  let maxDeg=0,pin=-1,degree;
  for(let i=0;i<n;i++)if(live&(1<<i)){
   let v=adj[i]&live;degree=0;for(;v;v&=v-1)degree++;
   if(degree>maxDeg){pin=i;maxDeg=degree;}
  }
  if(!maxDeg)return true;
  if(!k)return false;
  if(hasCover(adj,k-1,live^(1<<pin)))return true;
  return maxDeg<=k&&hasCover(adj,k-maxDeg,live&~adj[pin]);
 }
 const all=(1<<n)-1;
 for(const mask of bags){
  const adj=new Uint32Array(n);
  for(let e=0;e<coords.length;e++)if(edgeColors[e]&mask){const [a,b]=coords[e];adj[a]|=1<<b;adj[b]|=1<<a;}
  if(hasCover(adj,n-minSites,all))return {ok:false,rule:'small-palette-'+minSites};
 }return {ok:true};
}

function secondary(n,edges,cap,components){const {rangeProp,congruentFrames,inducedPalette}=components;const f=congruentFrames(arg=>rangeProp(arg,cap,7),cap,9);return arg=>{const r=f(arg);if(!r.ok)return r;const p=inducedPalette(n,r.domains,127,7,9,7);return p.ok?r:p;};}

function run(n,limit){
 const cap=n===11?9:10,pairs=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)pairs.push([a,b]);
 const candidates=diameterGraphs(n,5);
 return {n,cap,limit,rows:candidates.map((g,i)=>{
   const edges=g.w.map(j=>pairs[j]);
   const grade=secondary(n,edges,cap,{rangeProp,congruentFrames,inducedPalette});
   return {i,...decide(n,edges,grade,limit)};
 })};
}

module.exports={inducedPalette,secondary,run};
if(require.main===module){
 const n=Number(process.argv[2]),limit=Number(process.argv[3]||10000);
 if(![11,12,13].includes(n))throw Error('Choose 11, 12, or 13 endpoints.');
 console.log(JSON.stringify(run(n,limit)));
}
