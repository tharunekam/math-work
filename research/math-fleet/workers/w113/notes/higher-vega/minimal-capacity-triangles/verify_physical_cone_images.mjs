import {readFileSync} from 'node:fs';
function coneIsomorphisms(adjacency,sourceMask,core,distinguished){
 const idx=adjacency.map((_,i)=>i),A=idx.filter(i=>sourceMask>>i&1),pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const sig=(v,M)=>{const nn=idx.filter(j=>M>>j&1&&adjacency[v]>>j&1);return nn.map(j=>pop(adjacency[j]&M)).sort((a,b)=>a-b).join(',');};
 const SA=A.map(i=>sig(i,sourceMask)),out=[];
 const sorted=SA.slice().sort().join(';');
 for(let M=1;M<65536;M++)if(pop(M)===A.length){
 const B=idx.filter(j=>M>>j&1),SB=B.map(j=>sig(j,M));if(SB.slice().sort().join(';')!==sorted)continue;
 const opt=A.map((i,k)=>B.filter((j,l)=>SA[k]===SB[l])),order=A.map((x,k)=>k).sort((x,y)=>opt[x].length-opt[y].length),f=Array(A.length).fill(-1),images=new Map();let total=0;
 function walk(d,used){if(d===A.length){total++;const C=core.map(i=>f[A.indexOf(i)]).sort((a,b)=>a-b),s=f[A.indexOf(distinguished)];images.set(C.join(',')+'/'+s,{core:C,site:s,sourceToTarget:f.slice()});return;}const k=order[d];for(const j of opt[k]){
 if(used>>j&1)continue;let valid=true;for(let z=0;z<d;z++){const q=order[z];if((adjacency[A[k]]>>A[q]&1)!==(adjacency[j]>>f[q]&1)){valid=false;break;}}
 if(valid){f[k]=j;walk(d+1,used|1<<j);}
 }}
 walk(0,0);if(total)out.push({mask:M,isomorphisms:total,images:[...images.values()]});
 }
 return {sourceMask,core,distinguished,sourceOrder:A,targets:out};
}
const adj=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
const actual={hard:coneIsomorphisms(adj,24542,[1,2,4,7,8],8),easy:coneIsomorphisms(adj,56286,[1,3,4,6,7],1)};
const expected=JSON.parse(readFileSync(new URL('./physical-cone-images.json',import.meta.url)));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('physical isomorphism mismatch');
console.log(actual.hard.targets.length,actual.easy.targets.length);
