import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||order!==21)throw Error('usage: node replay.mjs W402_DIRECT_DIR 21 OUT_B64');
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
function propagateGraph(startRows,startMarks,lib,limits={},observer){
 const n=startRows.length,all=(1<<n)-1,rows=startRows.slice();let forced=startMarks,totalEdges=0,steps=0,round=0;const pop=lib.population,adm=lib.admissible;
 const ord=(m)=>31-Math.clz32(m&-m);
 while(true){
  if(++round>n*n)throw Error("nonterminating propagation");
  const deg=rows.map(pop);let high=0,neighborsHigh=0,neighborsForced=0;
  for(let u=0;u<n;u++){if(deg[u]>=4){high|=1<<u;neighborsHigh|=rows[u]}if(forced&(1<<u))neighborsForced|=rows[u]}
  const result=(type,u=-1,v=-1)=>({type,u,v,forced,steps,totalEdges,round});
  if(pop(forced)>2)return result("three");
  if(high&neighborsHigh){const u=ord(high&neighborsHigh);return result("adjacentHigh",u,ord(rows[u]&high))}
  if(forced&neighborsHigh){const u=ord(forced&neighborsHigh);return result("high",u,ord(rows[u]&high))}
  if(forced&neighborsForced){const u=ord(forced&neighborsForced);return result("adjacent",u,ord(rows[u]&forced))}
  let blocked=0;for(let v=0;v<n;v++)if(((forced&(1<<v))&&deg[v]>=2)||(deg[v]>=3&&((neighborsHigh|neighborsForced)&(1<<v))))blocked|=1<<v;
  const knownPair=pop(forced)===2,options=[],newMarks=[];
  for(let u=0;u<n;u++){
   const bit=1<<u,ordinary=Boolean(((neighborsForced|neighborsHigh)&bit)||(knownPair&&!(forced&bit)));
   const floor=ordinary?3:2;
   if(deg[u]>=Math.max(3,floor))continue;
   const available=adm(rows,u)&~blocked&all;
   const cap=deg[u]+pop(available);
   if(cap<floor)return result("short",u);
   if(cap===2&&!(forced&bit))newMarks.push(u);
   if(cap===floor&&available)options.push([u,available,floor]);
  }
  if(newMarks.length){
   for(const u of newMarks){forced|=1<<u;steps++;observer?.({kind:"mark",u})}continue
  }
  if(!options.length||totalEdges>=(limits.edges??128))return result("open");
  // A tight row contains only genuine neighbors. Extend one edge at a time,
  // then recompute the geometric bounds against the newly certified graph.
  const [u,available,floor]=options[0],v=ord(available);
  if(rows[u]&(1<<v))throw Error("already set");
  observer?.({kind:"edge",u,v,floor});rows[u]|=1<<v;rows[v]|=1<<u;totalEdges++;steps++;
 }
}
function testPropagation(dag,lib,limits={}){
 const N=dag.nodes.length,closed=Array(N),rawCount={},survive={},eDepth={};let totalEdits=0,maxEdits=0;
 for(const b of dag.nodes){const e=BigInt(b.edges),rows=Array.from({length:b.size},(_,i)=>Number((e>>BigInt(22*i))&0x3fffffn));const evidence=[];const r=propagateGraph(rows,b.marks,lib,limits,s=>evidence.push(s));rawCount[r.type]=(rawCount[r.type]??0)+1;totalEdits+=r.totalEdges;maxEdits=Math.max(maxEdits,r.totalEdges);eDepth[r.totalEdges]=(eDepth[r.totalEdges]??0)+1;if(r.type!=="open")closed[b.id]={...r,evidence}}
 const keep=new Set,cuts=new Set,pivot=new Set,copies=new Set;
 function walk(i){if(keep.has(i))return;keep.add(i);const b=dag.nodes[i];if(closed[i]){cuts.add(i);survive[closed[i].type]=(survive[closed[i].type]??0)+1;return}if(b.prior!==undefined){copies.add(i);walk(b.prior);return}pivot.add(i);b.children.forEach(walk)}
 walk(0);return {cuts:[...cuts],closed,report:{nodes:N,initial_reasons:rawCount,totalEdits,maxEdits,by_edges:eDepth,reachable:keep.size,pivots:pivot.size,reuses:copies.size,closures:cuts.size,retained_reasons:survive}};
}
function verifyEditProofs(dag,proof){
 const report={checked_rows:0,reverse_path_queries:0,verified_edits:0,edge_insertions:0,mark_insertions:0,retained_nodes:0,retained_refutations:0,by_reason:{},max_steps:0};const codes=Array(dag.nodes.length).fill(null);
 const pop=m=>{let k=0;for(;m;m&=m-1)k++;return k};
 const expected=new Set(proof.cuts);
 const checkedIds=new Set;
 function visit(i){if(checkedIds.has(i))return;checkedIds.add(i);const row=dag.nodes[i],data=proof.closed[i];if(data){if(!expected.has(i))throw Error("orphaned claim");verify(row,data);report.retained_refutations++;return}
  if(row.prior!==undefined){if(row.prior>=i)throw Error("forward original reuse");visit(row.prior)}else row.children.forEach(visit)}
 function verify(b,d){
  const n=b.size,edges=BigInt(b.edges),rows=Array.from({length:n},(_,i)=>Number((edges>>BigInt(22*i))&((1n<<22n)-1n)));let marks=b.marks;const allowedCache=new Map;
  function witnessRow(u){if(allowedCache.has(u))return allowedCache.get(u);let m=0;report.checked_rows++;
   function reverse(v,used,k){if(k===0)return v===u;if(v===u)return false;
    for(let a=rows[v]&~used;a;a&=a-1){const x=a&-a;if(reverse(31-Math.clz32(x),used|x,k-1))return true}return false}
   for(let v=0;v<n;v++)if(v!==u&&!(rows[u]&(1<<v))){report.reverse_path_queries++;if(![3,7,15].some(k=>reverse(v,1<<v,k)))m|=1<<v}
   allowedCache.set(u,m);return m
  }
  function lower(u){if(!(marks&(1<<u))&&pop(marks)>=2)return 3;for(let v=0;v<n;v++)if((rows[u]&(1<<v))&&((marks&(1<<v))||pop(rows[v])>=4))return 3;return 2}
  function upper(u){let sup=rows[u];const a=witnessRow(u);
   for(let v=0;v<n;v++)if(a&(1<<v)){
    const degree=pop(rows[v]);if((marks&(1<<v))&&degree>=2)continue;
    let capped=false;if(degree>=3)for(let w=0;w<n;w++)if((rows[v]&(1<<w))&&((marks&(1<<w))||pop(rows[w])>=4)){capped=true;break}
    if(!capped)sup|=1<<v
   }return sup
  }
  const operations=[];
  for(const step of d.evidence){
   const u=step.u,possible=upper(u);
   if(step.kind==="mark"){if(pop(possible)>2)throw Error("unsupported degree-two mark");marks|=1<<u;operations.push(2*u);report.mark_insertions++}
   else{const v=step.v;if(pop(possible)>lower(u)||!(possible&(1<<v))||rows[u]&(1<<v))throw Error("edge not forced");
    rows[u]|=1<<v;rows[v]|=1<<u;allowedCache.clear();operations.push(1+2*(u+32*v));report.edge_insertions++}
   report.verified_edits++
  }
  let valid=false;
  if(d.type==="short")valid=pop(upper(d.u))<lower(d.u);
  if(d.type==="three")valid=pop(marks)>2;
  if(d.type==="adjacent")valid=Boolean((marks&(1<<d.u))&&(marks&(1<<d.v))&&(rows[d.u]&(1<<d.v)));
  if(d.type==="high")valid=Boolean((marks&(1<<d.u))&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(d.type==="adjacentHigh")valid=Boolean(pop(rows[d.u])>=4&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(!valid)throw Error("invalid terminal reason "+b.id);report.by_reason[d.type]=(report.by_reason[d.type]??0)+1;report.max_steps=Math.max(report.max_steps,operations.length);
  codes[b.id]={operations,type:d.type,u:d.u,v:d.v}
 }
 visit(0);report.retained_nodes=checkedIds.size;if(expected.size!==report.retained_refutations||report.retained_nodes!==proof.report.reachable)throw Error("dependency closure mismatch");return {report,codes}
}
function encodeEvidence(codes){const types=["short","three","adjacent","high","adjacentHigh"],bs=[];function write(x){do{const w=x%128;x=Math.floor(x/128);bs.push(w+(x?128:0))}while(x)}for(const c of codes){if(!c){write(0);continue}write(1+types.indexOf(c.type)+8*c.operations.length);for(const op of c.operations)write(op);if(c.type!=="three")write(c.u);if(["adjacent","high","adjacentHigh"].includes(c.type))write(c.v)}return Uint8Array.from(bs)}
const {admissible,population}=await import(new URL('../physical.mjs',base));
const raw=JSON.parse(readFileSync(new URL('packed/order21.json',base),'utf8'));
const dag=localData(21,raw,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'));
const search=testPropagation(dag,{admissible,population});
const verification=verifyEditProofs(dag,search);
const evidence=Buffer.from(encodeEvidence(verification.codes)).toString('base64');
if(createHash('sha256').update(evidence).digest('hex')!=='13ace4acec1bc18a209f0303d7016ed2f3c83424631f9b2e227211e9a2c4f770')throw Error('unexpected evidence');
writeFileSync(output,evidence+'\n');
console.log(JSON.stringify({graph:search.report,independent:verification.report},null,2));
