'use strict';
const {audit}=require('./unit21_neighborhood_audit.cjs');
const {insertionVector}=require('./unit_two_site_search.cjs');
function search(starts,bound,limit){
 const n=starts[0].length,cap=n**3,seen=new Map(),queue=[],freq=Array(bound+1).fill(0);let best=Infinity;
 function accept(row,previous,edit,energy){
   const key=row.join(',');if(seen.has(key))return;
   if(energy<=best&&audit(row).energy!==energy)throw Error('invalid incremental cost');
   best=Math.min(best,energy);freq[energy]++;let record={row,previous,edit,energy};seen.set(key,queue.length);queue.push(record);
 }
 for(const row of starts){let c=audit(row).energy;if(c>bound||row.some((x,j)=>x>(j+1)**3))throw Error('bad start');accept(row,null,null,c)}
 let i=0,tests=0;
 for(;i<queue.length&&i<limit&&best;i++){
   const r=queue[i].row;
   for(let j=1;j<n;j++){const fixed=r.filter((x,k)=>k!==j),s=insertionVector(fixed,cap);let k=0;
     for(let x=1;x<=cap;x++){while(k<fixed.length&&fixed[k]<x)k++;
       if(x===r[j]||s[x]>bound||fixed[k]===x||x>(k+1)**3)continue;
       let fit=true;for(let z=0;z<fixed.length;z++){if(fixed[z]>(z+1+(z>=k?1:0))**3){fit=false;break}}
       if(!fit)continue;tests++;accept(fixed.slice(0,k).concat(x,fixed.slice(k)),i,[j,x],s[x]);}
   }
 }
 const want=queue.findIndex(r=>r.energy===best),path=[];for(let i=want;i!==null;i=queue[i].previous)path.push(queue[i]);path.reverse();
 return {n,bound,processed:i,discovered:queue.length,complete:i===queue.length,min:best,nativeInsertionEdges:tests,energyFrequency:freq,bestPath:path,seeds:starts};
}
if(typeof module!=='undefined'&&require.main===module){const input=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(search(input,+process.argv[3],+process.argv[4]),null,2));}
if(typeof module!=='undefined')module.exports={search};
