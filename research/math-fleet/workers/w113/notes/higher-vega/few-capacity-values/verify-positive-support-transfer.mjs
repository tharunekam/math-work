import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {makeHost} from './three-capacity-geometry.mjs';

const limit=Number(process.argv[2]||16);
if(!Number.isInteger(limit)||limit<1||limit>16)throw Error('invalid maximum occupied size');
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const bispo=read('../bispo-domains/bispo-domains.json');
const marked=read('../capacity-price-cones/pole-certificates/marked-host-support-certificate.json');
const embeds=read('../capacity-price-cones/pole-certificates/marked-support-embedding-certificate.json');
const original=makeHost('vega'),signature=makeHost('marks'),sites=original.map((_,i)=>i);
deepStrictEqual(marked.original_rows,signature);
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
const used=m=>sites.filter(i=>(m>>i)&1);
function validMap(A,m,B,n,perm,injective){
 const s=used(m),image=s.map(i=>perm[i]);
 if(perm.length!==16||image.some(j=>!Number.isInteger(j)||j<0||j>=B.length||!(n>>j&1)))return false;
 if(injective&&(pop(n)!==s.length||new Set(image).size!==s.length))return false;
 return s.every(i=>s.every(j=>!(A[i]>>j&1)||!!(B[perm[i]]>>perm[j]&1)));
}
function isomorphism(A,m,B,n){
 if(pop(m)!==pop(n))return null;
 const source=used(m),target=used(n),pa=source.map(i=>pop(A[i]&m)),pb=target.map(j=>pop(B[j]&n));
 if(pa.slice().sort().join()!==pb.slice().sort().join())return null;
 const perm=sites.map(()=>-1);
 function extend(left,taken){
  if(!left.length)return perm.slice();
  let next=-1,best=null;
  for(const i of left){
   const options=target.filter(j=>!(taken>>j&1)&&pop(A[i]&m)===pop(B[j]&n)&&source.every(k=>perm[k]<0||((A[i]>>k)&1)===((B[j]>>perm[k])&1)));
   if(!options.length)return null;
   if(best===null||options.length<best.length){next=i;best=options;}
  }
  for(const j of best){perm[next]=j;const p=extend(left.filter(i=>i!==next),taken|(1<<j));if(p)return p;perm[next]=-1;}
  return null;
 }
 return extend(source,0);
}
const residual=new Set(bispo.remaining),vegaDomains=[...bispo.original_vega13_domains,...bispo.bispo_domains.map(d=>d.mask)];
const vegaReps=[];
for(const m of [...residual].sort((a,b)=>a-b)){
 if(!vegaReps.some(n=>isomorphism(original,m,original,n)))vegaReps.push(m);
}
if(vegaReps.length!==31||residual.size!==108)throw Error('Vega support census');
const classes=new Map();
for(const c of marked.classes)for(const m of c.masks){
 if(classes.has(m)||!isomorphism(signature,m,signature,c.representative))throw Error('marked class');
 classes.set(m,c.representative);
}
if(classes.size!==267)throw Error('marked residual count');
const left=new Map(embeds.injective_into_Vega16.map(q=>[q.source,q]));
const right=new Map();
for(const q of embeds.same_cardinality_marked_containments){
 if(!validMap(signature,q.source,signature,q.marked_target,q.map,true))throw Error('marked embedding');
 if(!right.has(q.source))right.set(q.source,q);
}
for(const q of left.values())if(!validMap(signature,q.source,original,q.vega16_target,q.map,true))throw Error('Vega embedding');
const terminals=new Set(embeds.irreducible_new_by_equal_size_embeddings);
const direct=new Map();
function proof(name,mask){
 const id=name==='vega'?mask:'marked'+mask,key=String(id);
 if(direct.has(key))return key;
 if(mask===65535){
   const host=name==='vega'?'vega':'marks',table=read('three-size-full-replay.json').hosts[host];
   deepStrictEqual(table.map(q=>q.minimum_group_size),[1,2,3,4,5]);
   direct.set(key,{sites:16,orbits:table.reduce((s,q)=>s+q.representatives,0),native_outputs:5});return key;
 }
 const raw=read('three-size-supports/actual-'+key+'.json'),packet=read('three-size-supports/'+key+'.json');
 if(raw.length!==1||raw[0].mask!==id||packet.mask!==id||raw[0].sites!==pop(mask))throw Error('physical support binding');
 const ks=Array.from({length:Math.floor(pop(mask)/3)},(_,i)=>i+1);
 deepStrictEqual(raw[0].rows.map(r=>r.minimum_group_size),ks);
 deepStrictEqual(packet.classes.map(r=>r.minimum_group),ks);
 if(!raw[0].rows.every((r,i)=>r.host===id&&r.representatives===r.empty+r.standard_single_policy+r.extra_regions&&r.extra_regions===packet.classes[i].recipes.length))throw Error('physical replay totals');
 direct.set(key,{sites:pop(mask),orbits:raw[0].representatives,native_outputs:1});return key;
}
function vega(m){
 if(!residual.has(m)){
  if(!vegaDomains.some(d=>(m&d)===m))throw Error('original unrestricted support');
  return 'unrestricted Vega';
 }
 const n=vegaReps.find(r=>isomorphism(original,m,original,r));if(n===undefined)throw Error('original residual');
 return proof('vega',n);
}
function marks(m){
 if(!classes.has(m)){
  if(![...marked.vega13_maximal_maps,...marked.extra_f4_maximal_maps].some(q=>(q.mask&m)===m))throw Error('missing unrestricted marked map');
  return 'unrestricted signature';
 }
 let rep=classes.get(m);const seen=new Set();
 while(!terminals.has(rep)){
   if(seen.has(rep))throw Error('cyclic embedding');seen.add(rep);
   if(left.has(rep))return vega(left.get(rep).vega16_target);
   const q=right.get(rep);if(!q)throw Error('incomplete transfer');rep=q.marked_target;
 }
 return proof('marks',rep);
}
const counts={},resolved={};
for(const [host,method,rem]of [['vega',vega,residual],['marks',marks,classes]]){
 const table=Array.from({length:limit+1},()=>({supports:0,unrestricted:0,residual:0})),targets={};
 for(let m=0;m<65536;m++){const size=pop(m);if(size>limit)continue;
  const p=method(m),c=table[size];c.supports++;if(rem.has(m)){c.residual++;targets[m]=p;}else c.unrestricted++;
 }
 counts[host]=table;resolved[host]=targets;
}
console.log(JSON.stringify({maximum_occupied:limit,counts,physical_direct:Object.fromEntries(direct),residual_targets:resolved},null,2));
