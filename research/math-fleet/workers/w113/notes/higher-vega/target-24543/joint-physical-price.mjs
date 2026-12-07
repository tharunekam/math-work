import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {endpoints,treePrice} from '../target-22526/search-price-portfolios.mjs';
import {boxedHalf} from './box-policy-vector.mjs';
import {joint} from './physical-joint-game.mjs';
import {certifyBoxLottery} from './sharp-repaired-price.mjs';
import {makeLP} from './joint-game-client.mjs';

// Candidate off-diagonal costs are priced on the actual ordered physical sites.
// The returned integer portfolio is validated on the complete supplied hull.
export function jointPhysicalPrice({vertices:V,neighborMasks:nb,greedyPolicies,sharpPolicies:sharp={}}, options={}) {
 const n=nb.length;
 if(!V.length||V.some(v=>v.length!==n)||!greedyPolicies.length)throw Error('missing physical corner or seed selectors');
const dot=(a,b)=>{let s=0;for(let k=0;k<n;k++)s+=a[k]*b[k];return s;};
let state=options.seed??725633;const R=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296);
const S=V.map(v=>v.reduce((a,b)=>a+b)), map=V.map(()=>new Map), H=V.map(()=>[]);
function insert(i,y){
 let idx=map[i].get(y.toString());if(idx!==undefined)return idx;
 const dy=nb.map(m=>y.reduce((s,a,j)=>s+a*(m>>j&1),0)),x=y.map(t=>t/(2*S[i])),d=dy.map(t=>t/(2*S[i]));
 idx=H[i].length;H[i].push({y,x,d,e:25*dot(x,d)});map[i].set(y.toString(),idx);return idx;
}
const columns=[],keys=new Set(),add=c=>{if(!keys.has(c.toString())){columns.push(c);keys.add(c.toString());}};
const tight=V.flatMap((v,i)=>{const a=v.filter(x=>x>0),m=v.reduce((s,x,j)=>s|((x>0)<<j),0);return a.length===5&&a.every(x=>x===a[0])&&sharp[m]?[[i,sharp[m].map(y=>insert(i,y.map(t=>t*a[0])))]]:[];});
for(const p of greedyPolicies){
 const c=V.map((v,i)=>insert(i,boxedHalf(v,p,0,nb)));add(c);
 for(const z of [0,1]){const b=c.slice();for(const [i,y] of tight)b[i]=y[z];add(b);}
}
for(let i=0;i<V.length;i++){
 const E=endpoints(V[i],nb,options.endpointLimit??1.5).sort((a,b)=>a.e-b.e);
 const lim=options.sampleLimit??180;for(const e of E.slice(0,30))insert(i,e.y);
 for(let k=0;k<Math.min(2*lim,E.length);k++)insert(i,E[Math.floor(E.length*Math.pow(R(),1.4))].y);
}

 const service=makeLP();
 let result;
 try {
   result=joint({H,S,R,dot,columns},service.solve,{
      tree:treePrice,iter:options.iterations||350,restarts:options.restarts??8,samplePairs:options.samplePairs??3500,
      check:options.onCheck
   });
 } finally {service.close();}
 if(!result.success)return {reason:result.fail,stats:result.info};
 const choices=result.active.map(([column,weight])=>({
    half:column.map((j,i)=>H[i][j].y),weight
 }));
 const proof=certifyBoxLottery(V,nb,choices);
 return proof?{proof,stats:result.info}:{reason:'exact reconstruction',stats:result.info};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
 const [input,output,settings]=process.argv.slice(2);
 const data=JSON.parse(readFileSync(input,'utf8'));
 const result=jointPhysicalPrice(data,settings?JSON.parse(settings):{});
 writeFileSync(output,JSON.stringify(result)+'\n');
 console.log(JSON.stringify({positive:!!result.proof,stats:result.stats}));
}
