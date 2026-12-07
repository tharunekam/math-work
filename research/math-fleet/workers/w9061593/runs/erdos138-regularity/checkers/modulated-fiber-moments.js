'use strict';
const mod=(x,p)=>((x%p)+p)%p;
function assert(x,msg){if(!x)throw Error(msg);}
function msumLaw(points,p,m){
 let current=new Map([[0,new Map([[0,1n]])]]);
 for(let k=1;k<=m;k++){
   const next=new Map();
   for(const [x,values] of current)for(const [y,c] of values)for(const [a,b] of points){
     const t=mod(x+a,p),v=mod(y+b,p);if(!next.has(t))next.set(t,new Map());
     const row=next.get(t);row.set(v,c+(row.get(v)||0n));
   }
   current=next;
 }
 let total=0n,moment=0n;for(const values of current.values()){
   assert(values.size===1,'all m-sum graph contributions one output');const c=values.values().next().value;
   total+=c;moment+=c*c;
 }
 assert(total===BigInt(points.length)**BigInt(m),'complete multiset multiplicity');
 return {rowCount:current.size,orderedTuples:String(total),balancedPairMultiplicity:String(moment)};
}
function differences(points,p){
 const n=Array(p).fill(0),g=Array(p).fill(null);
 for(const [a,fa] of points)for(const [b,fb] of points){
   const t=mod(a-b,p),z=mod(fa-fb,p);assert(g[t]===null||g[t]===z,'failure of unconditional origin phase');g[t]=z;n[t]++;
 }
 return {n,g};
}
function exactSmall(points,p,u){
 const {n,g}=differences(points,p);const moments=Array.from({length:p},()=>Array(p).fill(0));
 for(let k=0;k<p;k++){
   const coeff=Array(p).fill(0);
   for(const [x,fx] of points)for(const [y,fy] of points)coeff[mod(u*(fx-fy)-k*(x-y),p)]++;
   const forth=Array(p).fill(0);for(let a=0;a<p;a++)for(let b=0;b<p;b++)forth[mod(a+b,p)]+=coeff[a]*coeff[b];
   for(let t=0;t<p;t++)for(let a=0;a<p;a++)moments[t][mod(a+k*t,p)]+=forth[a];
 }
 let zeros=0;
 for(let t=0;t<p;t++){
   const physical=Array(p).fill(0);
   for(let h=0;h<p;h++)if(n[h]&&n[mod(h+t,p)])physical[mod(u*(g[mod(h+t,p)]-g[h]),p)]+=p*n[h]*n[mod(h+t,p)];
   const discrepancy=moments[t].map((v,i)=>v-physical[i]);assert(discrepancy.every(v=>v===discrepancy[0]),'exact character-polynomial moment');
   if(!physical.some(Boolean))zeros++;
 }
 return zeros;
}
let little=0,nontrivial=0,checked=0,zeros=0;
for(const p of [5,7,11,13,17,19,23]){
 for(let a=2;a<p;a++){
   const points=[[0,0],[1,0],[a,1]];
   try{differences(points,p);}catch{continue;}
   little++;
   for(let u=0;u<p;u++){zeros+=exactSmall(points,p,u);checked+=p;if(u)nontrivial++;}
 }
}
const p=2017,radix=53,points=[];
for(let a=0;a<5;a++)for(let b=0;b<4;b++)points.push([a+radix*b,b]);
const wide={};for(const m of [2,4,6,8,12])wide[m]=msumLaw(points,p,m);
const {n,g}=differences(points,p),D=Array(p).fill(false);
for(let i=0;i<p;i++)if(n[i])for(let j=0;j<p;j++)if(n[j])D[mod(i-j,p)]=true;
let longest=0,q=null;for(let t=1;t<p;t++){
 let v=0;while(v<p&&!D[mod((v+1)*t,p)])v++;
 if(v>longest){longest=v;q=t;}
}
const mass=p*n.reduce((a,b)=>a+b*b,0),N=longest+1;
for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(i!==j)for(let h=0;h<p;h++)
 assert(!(n[h]&&n[mod(h+(i-j)*q,p)]),'exact Fejer off-diagonal');
const out={exactCyclotomicTwistedInversion:{scalarMapDomains:little,nonzeroModulations:nontrivial,spectralMoments:checked,identicallyVanishingDirections:zeros},nonlinearTwelveFreimanFiber:{p,radix,size:points.length,fullOrderedSumFibers:wide,missingCommonStep:q,consecutiveMissingMultiples:longest,outputModulations:p,centerChoices:p,certifiedModulationCenterPairs:p*p,diagonalRawFourthMass:mass,unnormalizedFejerTotal:N*mass,individualWeightFractionAtMost:'1/'+N,shortArcWeightFractionAtMost:'2/'+N}};
console.log(JSON.stringify(out,null,2));
