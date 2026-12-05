'use strict';

function frobeniusKramerMesner(){
 const n=66,vs=Array.from({length:12},(_,i)=>i),es=[],eid=Array.from({length:12},()=>Array(12).fill(-1)),key=B=>B.slice().sort((a,b)=>a-b).join(',');
 for(let b=1;b<12;b++)for(let a=0;a<b;a++){eid[a][b]=eid[b][a]=es.length;es.push([a,b]);}
 const perms=[];for(let u of [1,3,9,5,4])for(let v=0;v<11;v++){const f=vs.map(x=>x===11?x:(u*x+v)%11);perms.push(es.map(([a,b])=>eid[f[a]][f[b]]));}
 const cid=new Int16Array(n*n).fill(-1),colors=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++)if(cid[n*b+a]<0){const h=colors.length,orb=new Set();for(const f of perms){let A=f[a],B=f[b];cid[n*A+B]=cid[n*B+A]=h;orb.add(n*Math.max(A,B)+Math.min(A,B));}colors.push(orb.size);}
 if(colors.length!==39||colors.some(x=>x!==55))throw Error('unfree pair action');
 const short=[],mult=perms[11],seen=new Set(),cycles=[];for(let x=0;x<n;x++)if(!seen.has(x)){const cy=[];let v=x;while(!seen.has(v)){seen.add(v);cy.push(v);v=mult[v];}cycles.push(cy);}
 const single=cycles.find(c=>c.length===1)[0];for(const T of cycles.filter(c=>c.length===5)){const B=[single,...T].sort((a,b)=>a-b),counts=new Array(39).fill(0);for(let j=1;j<6;j++)for(let i=0;i<j;i++)counts[cid[n*B[j]+B[i]]]++;
  if(counts.every(x=>x===0||x===5))short.push({B,colors:counts.flatMap((v,i)=>v?[i]:[])});}
 const fullL=0x7fffffff,fullH=255,low=new Int32Array(39),hi=new Int32Array(39);for(let i=0;i<39;i++){if(i<31)low[i]=1<<i;else hi[i]=1<<(i-31);}
 const catalog=new Map(),block=[],byLow=new Map();let rainbow=0;
 function enumerate(start,l,h){if(block.length===6){rainbow++;const k=h*2147483648+l;if(!catalog.has(k))catalog.set(k,block.slice());return;}
  for(let x=start;x+6-block.length<=n;x++){let lo=l,up=h,ok=true;for(const y of block){const c=cid[x*n+y];if((lo&low[c])||(up&hi[c])){ok=false;break;}lo|=low[c];up|=hi[c];}if(ok){block.push(x);enumerate(x+1,lo,up);block.pop();}}
 }
 enumerate(0,0,0);
 const shortMask=short.map(a=>a.colors.reduce(([l,h],i)=>[l|low[i],h|hi[i]],[0,0]));
 const solution=[];let choiceFamilies=0,found=0; const near132=[],nearHist={}; let nearCount=0;
 function choose(k,t,L,H,ss){if(!t){choiceFamilies++;const wantL=fullL^L,wantH=fullH^H;
   if(ss.length===13){if(!wantL&&!wantH){found++;solution.push({short:ss.slice(),large:[]});}return;}
   if(ss.length===8){const b=catalog.get(wantH*2147483648+wantL);if(b){found++;solution.push({short:ss.slice(),large:[b]});}return;}
   for(const [key,B] of catalog){const h=Math.floor(key/2147483648),l=key%2147483648;if((l&L)||(h&H))continue;let comp=(wantH^h)*2147483648+(wantL^l);if(comp>=key&&catalog.has(comp)){found++;if(solution.length<450)solution.push({short:ss.slice(),large:[B,catalog.get(comp)]});}}
   return;}
  for(let i=k;i+t<=short.length;i++){const [l,h]=shortMask[i];if((L&l)||(H&h))continue;ss.push(i);choose(i+1,t-1,L|l,H|h,ss);ss.pop();}
 }
 for(const count of [3,8,13])choose(0,count,0,0,[]);
 function near(k,t,L,H,ss){if(!t){
 const cand=[];for(const [key,B] of catalog){const h=Math.floor(key/2147483648),l=key%2147483648;if(!(l&L)&&!(h&H))cand.push([l,h,B]);}
 const add=(small,large)=>{nearCount++;nearHist[small.length]=(nearHist[small.length]||0)+1;if(near132.length<30)near132.push({short:small.slice(),large});};
 if(ss.length===7){for(const [l,h,B] of cand)add(ss,[B]);}
 if(ss.length===2){for(let i=1;i<cand.length;i++){const [l,h,B]=cand[i];for(let j=0;j<i;j++){const [x,y,A]=cand[j];if(!(l&x)&&!(h&y))add(ss,[A,B]);}}}return;}
 for(let i=k;i+t<=short.length;i++){const [l,h]=shortMask[i];if((L&l)||(H&h))continue;ss.push(i);near(i+1,t-1,L|l,H|h,ss);ss.pop();}}
 for(const k of [2,7])near(0,k,0,0,[]);
 return {edgeLabels:es,group:perms,short,catalogMasks:catalog.size,rainbow,choiceFamilies,solution,found,nearCount,nearHist,near132};
}

const x=frobeniusKramerMesner();
const seed=x.near132[0],checks=new Set(),blocks=new Map();
for(const base of seed.short.map(i=>x.short[i].B).concat(seed.large))for(const perm of x.group){const B=base.map(i=>perm[i]).sort((a,b)=>a-b);blocks.set(B.join(','),B);}
for(const B of blocks.values())for(let j=1;j<6;j++)for(let i=0;i<j;i++){const p=66*B[j]+B[i];if(checks.has(p))throw Error('repeated pair in packing');checks.add(p);}
if(blocks.size!==132||checks.size!==1980)throw Error('incorrect packing');
console.log(JSON.stringify({groupOrder:x.group.length,pairOrbits:39,regularRainbowSixSets:x.rainbow,regularIncidenceMasks:x.catalogMasks,shortOrbitChoices:x.short.length,disjointFamiliesForFullIndex:x.choiceFamilies,completeIncidenceSelections:x.found,index132IncidenceSelections:x.nearCount,firstPackingBaseBlocks:seed.short.map(i=>x.short[i].B).concat(seed.large),firstPackingBlocks:blocks.size,firstPackingPairs:checks.size},null,2));
