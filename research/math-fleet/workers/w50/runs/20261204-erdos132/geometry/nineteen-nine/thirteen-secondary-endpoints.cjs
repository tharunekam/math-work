'use strict';
const {diameterGraphs}=require('../sparse-shell/thirteen-secondary-diameters.js');
const {congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {rangeProp,decide}=require('./branch-endpoints.cjs');

const subsetChecks=new Map();
function smallPalette(n,k,palette,minSites,minColors){
 const id=Array.from({length:n},()=>[]),bits=new Uint8Array(1<<k);
 for(let i=1;i<bits.length;i++)bits[i]=bits[i>>1]+(i&1);
 let e=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=e++;
 return function(d){
  function visit(next,chosen,count,union){
   const required=minSites-count;
   for(let x=next;x<=n-required;x++){
    let colors=union;
    for(let v=chosen;v;v&=v-1){colors|=d[id[x][31-Math.clz32(v&-v)]]&palette;if(bits[colors]>=minColors)break;}
    if(bits[colors]>=minColors)continue;
    if(required===1||visit(x+1,chosen|(1<<x),count+1,colors))return true;
   }
   return false;
  }
  return visit(0,0,0,0)?{ok:false,rule:'small-palette-'+minSites}:{ok:true};
 };
}
function inducedPalette(n,edgeColors,palette,K=9,minSites=9,minColors=7){
 const size=palette.toString(2).replace(/0/g,'').length;
 if(minSites>n||minColors<1||minColors>size)return {ok:true};
 const tag=[n,K,palette,minSites,minColors].join(',');
 if(!subsetChecks.has(tag))subsetChecks.set(tag,smallPalette(n,K,palette,minSites,minColors));
 return subsetChecks.get(tag)(edgeColors);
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
