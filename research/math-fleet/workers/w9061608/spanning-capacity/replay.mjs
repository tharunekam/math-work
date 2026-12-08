import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||order!==21)throw Error('usage: node generate.mjs W402_DIRECT_DIR 3|13|14|15 OUT_LEAN');
const base=pathToFileURL(resolve(dir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
function localData(order,source,verifyDirect,unpackWire,expandBank,fromBase64) {
 const nodes=[],parents=[], visits=[];
 const rank=bits=>{let n=0;for(;bits;bits&=bits-1)n++;return n;};
 function add(id,g,marks,payload){
  if(id!==nodes.length)throw Error('nonsequential node');
  const count=g.reduce((n,row)=>n+rank(row),0)/2;
  const depth=count+rank(marks)-(order-1);
  if(depth>parents.length)throw Error('unterminated DFS transition');
  parents.length=depth;
  if(depth){const p=nodes[parents[depth-1]];if(p.prior!==undefined)throw Error('copy has children');p.children.push(id);}
  let edges=0n;g.forEach((bits,i)=>{edges|=BigInt(bits)<<BigInt(22*i);});
  nodes.push({id,size:g.length,edges:'0x'+edges.toString(16),marks,children:[],...payload});
  parents.push(id);
 }
 verifyDirect(order,unpackWire(fromBase64(source.wire)),expandBank(order,fromBase64(source.bank)),{
   pivot(id,u,g,m,paths){add(id,g,m,{pivot:u,paths});},
   reuse(id,prior,old,_oldMarks,g,marks,image){
     if(old.length!==image.length)throw Error('image arity');
     let word=0n;image.forEach((v,i)=>{word|=BigInt(v)<<BigInt(5*i);});
     add(id,g,marks,{prior,word:'0x'+word.toString(16)});
   }
 });
 function post(i){for(const c of nodes[i].children)post(c);visits.push(i);}
 post(0);
 const seen=new Set;
 for(const i of visits){const node=nodes[i];if(node.prior!==undefined&&!seen.has(node.prior))throw Error('circular donor');seen.add(i)}
 if(seen.size!==nodes.length)throw Error('unreachable node');
 return {nodes,postorder:visits};
}
function capacityScan(dag,lib){
 const {admissible,population}=lib,{nodes,postorder}=dag,n=21,all=(1<<n)-1,rowsScale=(1n<<22n)-1n,closed=Array(nodes.length).fill(null),counts={low:0,three:0,adjacent:0,high:0},depth={},profile={tested_rows:0,passed:0};
 for(const b of nodes){if(b.size!==n)throw Error("requires a spanning board");const e=BigInt(b.edges),rows=Array.from({length:n},(_,i)=>Number((e>>BigInt(22*i))&rowsScale)),degree=rows.map(population);let high=0;for(let i=0;i<n;i++)if(degree[i]>=4)high|=1<<i;
   let force=b.marks,iter=0;const allowed=Array(n);let reason;
   while(true){
    let highOrForced=0;for(let i=0;i<n;i++)if(((high|force)>>i)&1)highOrForced|=rows[i];
    let restricted=0;
    for(let i=0;i<n;i++){if((degree[i]>=2&&(force&(1<<i)))||(degree[i]>=3&&(highOrForced&(1<<i))))restricted|=1<<i}
    const previous=force;let found=false;
    for(let u=0;u<n;u++){
      if((force&(1<<u))||degree[u]>=3)continue;
      if(allowed[u]===undefined){allowed[u]=admissible(rows,u);profile.tested_rows++}
      const cap=degree[u]+population(allowed[u]&~restricted);
      if(cap<2){reason={type:"low",u};found=true;break}
      if(cap===2)force|=1<<u;
    }
    if(found)break;
    if(population(force)>2){reason={type:"three",mask:force};break}
    for(let i=0;i<n;i++)if(force&(1<<i)){if(rows[i]&force){reason={type:"adjacent",u:i,mask:rows[i]&force};break}if(rows[i]&high){reason={type:"high",u:i,mask:rows[i]&high};break}}
    if(reason||force===previous)break;iter++;if(iter>2)throw Error("forced exception bound")
   }
   if(reason){closed[b.id]={...reason,steps:iter+1};counts[reason.type]++;depth[iter+1]=(depth[iter+1]??0)+1}else profile.passed++;
 }
 const keep=new Set,split=new Set,ref=new Set,cuts=new Set;
 function visit(i){if(keep.has(i))return;keep.add(i);const b=nodes[i];
  if(closed[i]){cuts.add(i);return}if(b.prior!==undefined){ref.add(i);visit(b.prior);return}split.add(i);b.children.forEach(visit)
 }
 visit(0);
 return {closed,report:{original:nodes.length,original_copies:nodes.filter(x=>x.prior!==undefined).length,initial_capacity_closures:Object.values(counts).reduce((a,b)=>a+b,0),by_reason:counts,passes_before_closure:depth,...profile,reachable:keep.size,reachable_splits:split.size,reachable_copies:ref.size,reachable_capacity_closures:cuts.size}};
}
function makeBoundsProofs(dag,closed,primitives){
 const {admissible,population}=primitives;
 const {nodes}=dag,keep=new Set;
 function dependency(i){if(keep.has(i))return;keep.add(i);const n=nodes[i];if(closed[i])return;if(n.prior!==undefined)dependency(n.prior);else n.children.forEach(dependency)}dependency(0);
 const proofs={},profile={nodes_with_exclusions:0,retained_exclusions:0,individual_promotions:0,independent_rows:0,independent_pair_queries:0,by_support_size:{},method:{}};
 for(const node of nodes){
  const reason=closed[node.id];if(!reason)continue;profile.nodes_with_exclusions++;
  const n=node.size,edges=BigInt(node.edges),rows=Array.from({length:n},(_,i)=>Number((edges>>BigInt(22*i))&0x3fffffn)),deg=rows.map(population),cache=new Map;
  let high=0;for(let i=0;i<n;i++)if(deg[i]>=4)high|=1<<i;
  function get(u){if(!cache.has(u))cache.set(u,admissible(rows,u));return cache.get(u)}
  function cap(u,force,allowed){let ban=0;for(let j=0;j<n;j++)if((deg[j]>=2&&(force&(1<<j)))||(deg[j]>=3&&(rows[j]&(high|force))))ban|=1<<j;return deg[u]+population(allowed&~ban)}
  function certifies(f,fn){
   if(reason.type==="low")return cap(reason.u,f,fn(reason.u))<2;
   if(reason.type==="three")return population(f)>=3;
   const u=reason.u;return Boolean(f&(1<<u))&&Boolean(rows[u]&reason.mask&(reason.type==="high"?high:f))
  }
  const candidates=[];let forced=node.marks;
  for(let r=0;r<3&&!certifies(forced,get);r++){
   let before=forced;
   for(let i=0;i<n;i++)if(!(forced&(1<<i))&&deg[i]<=2&&cap(i,forced,get(i))<=2){candidates.push(i);forced|=1<<i;if(certifies(forced,get))break}
   if(before===forced)break;
  }
  function validate(list,fn){
   let mask=node.marks;for(const i of list){if(cap(i,mask,fn(i))>2)return false;mask|=1<<i}return certifies(mask,fn)
  }
  if(!validate(candidates,get))throw Error("failure to reconstruct closure at "+node.id);
  for(let k=candidates.length-1;k>=0;k--){const smaller=candidates.toSpliced(k,1);if(validate(smaller,get))candidates.splice(k,1)}
  const selectedMask=candidates.reduce((m,i)=>m|(1<<i),node.marks);
  const item={kind:reason.type,promote:candidates};
  if(reason.type==="low")item.u=reason.u;
  if(reason.type==="adjacent"||reason.type==="high"){item.u=reason.u;const mask=rows[reason.u]&reason.mask&(reason.type==="high"?high:selectedMask);item.v=31-Math.clz32(mask&-mask)}
  if(keep.has(node.id)){
   const checked=new Map;
   const backward=u=>{
    if(checked.has(u))return checked.get(u);let allowed=0;profile.independent_rows++;
    function found(v,seen,k){if(!k)return v===u;if(v===u)return false;for(let rem=rows[v]&~seen;rem;rem&=rem-1){const bit=rem&-rem;if(found(31-Math.clz32(bit),seen|bit,k-1))return true}return false}
    for(let v=0;v<n;v++)if(v!==u&&!(rows[u]&(1<<v))){profile.independent_pair_queries++;if(![3,7,15].some(k=>found(v,1<<v,k)))allowed|=1<<v}
    if(allowed!==get(u))throw Error("directional path mismatch");checked.set(u,allowed);return allowed
   };
   if(!validate(candidates,backward))throw Error("independent proof failed");
   profile.retained_exclusions++;profile.individual_promotions+=candidates.length;profile.by_support_size[candidates.length]=(profile.by_support_size[candidates.length]??0)+1;profile.method[item.kind]=(profile.method[item.kind]??0)+1;
  }
  proofs[node.id]=item;
 }
 return {proofs,profile};
}
const {admissible,population}=await import(new URL('../physical.mjs',base));
const raw=JSON.parse(readFileSync(new URL('packed/order21.json',base),'utf8'));
const dag=localData(21,raw,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'));
const examined=capacityScan(dag,{admissible,population});
const result=makeBoundsProofs(dag,examined.closed,{admissible,population});
const bytes=[],types=['three','low','adjacent','high'];
for(const n of dag.nodes){
  const p=result.proofs[n.id];let code=0n;
  if(p){const detail=BigInt((p.u??0)+32*(p.v??0));
    const verts=p.promote.reduceRight((a,i)=>(a<<5n)+BigInt(i),detail);
    code=1n+BigInt(types.indexOf(p.kind))+(BigInt(p.promote.length)<<2n)+(verts<<5n);}
  do{const x=Number(code&127n);code>>=7n;bytes.push(x+(code?128:0));}while(code);
}
const b64=Buffer.from(bytes).toString('base64');
if(createHash('sha256').update(b64).digest('hex')!=='3cb58601ccc1a24a6348eebe9cd0e69077a9e08cc49de6b624638478575646a6')throw Error('incorrect restored capacity evidence');
writeFileSync(output,b64+'\n');
console.log(JSON.stringify({physical:examined.report,independent:result.profile},null,2));
