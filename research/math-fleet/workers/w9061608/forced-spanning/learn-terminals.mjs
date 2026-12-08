import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const [dir,output]=process.argv.slice(2);
if(!output)throw Error('usage: node generate.mjs W402_COMPLETE_DIRECTORY OUT_JSON');
const base=pathToFileURL(resolve(dir)+'/');
const physical=await import(new URL('physical.mjs',base)), refs=await import(new URL('reference-index.mjs',base));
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
function searchForcedSpanning(primitives,options={}){
 const order=21,{population,admissible,insertEdge,canonical,embedding,positiveIndex,explorePaths}=primitives;
 const identity=Array.from({length:order},(_,i)=>i),full=(1<<order)-1,rowsOf=new WeakMap,known=new Map,nodes=[];
 const counts={nodes:0,pivots:0,copies:0,positive_reuses:0,isomorphisms:0,terminal:0,forced_marks:0,forced_edges:0,max_depth:0,branch_edges:0,branch_marks:0};
 const index=positiveIndex(order,counts);let querying=-1;
 function reuse(old,image){const ref=rowsOf.get(old.rows)?.get(old.marked);if(!Number.isInteger(ref)||ref>=querying||nodes[querying].type)throw Error("bad prior");
  nodes[querying].type="copy";nodes[querying].prior=ref;nodes[querying].image=image.slice();counts.copies++}
 counts.traceReuse=reuse;
 function visit(original,seed,depth){
  const id=nodes.length,node={id,rows:original.slice(),marks:seed,edits:[]};nodes.push(node);counts.nodes++;counts.max_depth=Math.max(counts.max_depth,depth);
  const exact=canonical(original,seed,order),q=known.get(exact.key);querying=id;
  if(q){const image=[];exact.labels.forEach((v,i)=>image[q.labels[i]]=v);if(!embedding(q,original,seed,image,order))throw Error("bad isomorphism");reuse(q,image);counts.isomorphisms++;return id}
  if(explorePaths(original,order,options.reference??28,path=>index.lookup(original,seed,path)))return id;
  const rows=original.slice();let marked=seed;
  const res=propagateGraph(original,seed,primitives,{},edit=>{
   if(edit.kind==="mark"){marked|=1<<edit.u;node.edits.push(2*edit.u);counts.forced_marks++}
   else{rows[edit.u]|=1<<edit.v;rows[edit.v]|=1<<edit.u;node.edits.push(1+2*(edit.u+32*edit.v));counts.forced_edges++}
  });
  function remember(){let marks=rowsOf.get(original);if(!marks){marks=new Map;rowsOf.set(original,marks)}marks.set(seed,id);
   known.set(exact.key,{rows:original,marked:seed,labels:exact.labels});index.remember(original,seed,identity);return id}
  if(res.type!=="open"){node.type=res.type;node.u=res.u;node.v=res.v;counts.terminal++;return remember()}
  const degree=rows.map(population);let high=0,near=0,ends=0;
  for(let v=0;v<order;v++){if(degree[v]>=4){high|=1<<v;near|=rows[v]}if(marked&(1<<v))near|=rows[v]}
  let banned=0;for(let v=0;v<order;v++)if(((marked&(1<<v))&&degree[v]>=2)||(degree[v]>=3&&(near&(1<<v))))banned|=1<<v;
  if(options.all)ends=full;else explorePaths(rows,order,options.rotation??512,p=>{ends|=(1<<p[0])|(1<<p[order-1]);return false});
  function pick(vertices){let best=null;for(let bs=vertices;bs;bs&=bs-1){const bit=bs&-bs,u=31-Math.clz32(bit);if(marked&bit||degree[u]>=3)continue;
    const edges=admissible(rows,u)&~banned,mark=degree[u]===2&&population(marked)<2&&!(rows[u]&(marked|high));
    const count=population(edges)+Number(mark);
    if(!best||count<best.count)best={u,edges,mark,count};if(!count)break}return best}
  const best=pick(ends)??pick(full&~ends);if(!best)throw Error("surviving complete counterexample");
  node.type="pivot";node.u=best.u;node.children=[];counts.pivots++;
  if(best.mark){node.children.push(visit(rows,marked|(1<<best.u),depth+1));counts.branch_marks++}
  for(let t=best.edges;t;t&=t-1){const v=31-Math.clz32(t&-t);node.children.push(visit(insertEdge(rows,best.u,v),marked,depth+1));counts.branch_edges++}
  return remember()
 }
 let rows=Array(order).fill(0);for(let i=1;i<order;i++)rows=insertEdge(rows,i-1,i);visit(rows,0,0);delete counts.traceReuse;return {nodes,counts};
}
function verifyFreshTree(tree){
 const report={nodes:tree.nodes.length,checked_rows:0,reverse_path_queries:0,verified_edits:0,edge_insertions:0,mark_insertions:0,checked_pivots:0,checked_copies:0,verified_terminals:0,by_reason:{},max_steps:0};
 const pop=m=>{let k=0;for(;m;m&=m-1)k++;return k},visited=new Set,closed=new Set;
 function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i])}
 function walk(id){
  if(visited.has(id))throw Error("duplicate or circular tree edge");visited.add(id);
  const b=tree.nodes[id];
  if(!b||b.id!==id||b.rows.length!==21)throw Error("malformed board");
  if(b.type==="copy"){
   if(!closed.has(b.prior)||b.edits.length)throw Error("illegal copy dependency");
   const src=tree.nodes[b.prior],im=b.image;
   if(im.length!==21||new Set(im).size!==21||im.some(n=>n<0||n>=21))throw Error("non-permutation");
   for(let u=0;u<21;u++){if((src.marks&(1<<u))&&!(b.marks&(1<<im[u])))throw Error("missing mark");
    for(let v=0;v<21;v++)if((src.rows[u]&(1<<v))&&!(b.rows[im[u]]&(1<<im[v])))throw Error("missing edge")}
   report.checked_copies++;
  }else{
    const evidence=b.edits.map(k=>k%2?{kind:"edge",u:((k-1)/2)%32,v:Math.floor((k-1)/64)}:{kind:"mark",u:k/2});
    verify(b,{...b,evidence});
    if(b.type==="pivot")for(const c of b.children)walk(c)
  }
  closed.add(id)
 }
 function verify(b,d){
  const n=b.rows.length,rows=b.rows.slice();let marks=b.marks;const allowedCache=new Map;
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
  if(d.type==="pivot"){
   const u=d.u,degree=rows.map(pop),potential=upper(u);
   if((marks&(1<<u))||degree[u]>=3)throw Error("illegal pivot");
   let hi=0;for(let i=0;i<n;i++)if(degree[i]>=4)hi|=1<<i;
   const choices=[];
   if(degree[u]===2&&pop(marks)<2&&!(rows[u]&(marks|hi)))choices.push({rows,marks:marks|(1<<u)});
   for(let v=0;v<n;v++)if((potential&(1<<v))&&!(rows[u]&(1<<v))){const after=rows.slice();after[u]|=1<<v;after[v]|=1<<u;choices.push({rows:after,marks})}
   if(choices.length!==b.children.length)throw Error("lost a legal child at "+b.id);
   for(const [k,c] of choices.entries()){const child=tree.nodes[b.children[k]];if(!child||child.marks!==c.marks||JSON.stringify(child.rows)!==JSON.stringify(c.rows))throw Error("wrong child board at "+b.id)}
   report.checked_pivots++;return;
  }
  let valid=false;
  if(d.type==="short")valid=pop(upper(d.u))<lower(d.u);
  if(d.type==="three")valid=pop(marks)>2;
  if(d.type==="adjacent")valid=Boolean((marks&(1<<d.u))&&(marks&(1<<d.v))&&(rows[d.u]&(1<<d.v)));
  if(d.type==="high")valid=Boolean((marks&(1<<d.u))&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(d.type==="adjacentHigh")valid=Boolean(pop(rows[d.u])>=4&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(!valid)throw Error("invalid terminal reason "+b.id);report.by_reason[d.type]=(report.by_reason[d.type]??0)+1;report.max_steps=Math.max(report.max_steps,operations.length);
  report.verified_terminals++
 }

 const base=Array.from({length:21},(_,i)=>(i?1<<(i-1):0)|(i<20?1<<(i+1):0));
 if(!same(tree.nodes[0].rows,base)||tree.nodes[0].marks!==0)throw Error("wrong path root");
 walk(0);if(closed.size!==tree.nodes.length)throw Error("unreachable table");return report
}

function learnCores(tree,lib,propagate,limits={}){
 const order=21,identity=Array.from({length:21},(_,i)=>i),bank=[],seen=new Map;
 const counts={terminals:0,covered:0,positive_reuses:0,candidate_drops:0,deleted_chords:0,deleted_marks:0,total_chords:0,total_marks:0};
 const index=lib.positiveIndex(21,counts);let lastHit=null;
 index.trace=null;counts.traceReuse=(prior,image)=>{lastHit={prior,image}};
 const entries=tree.nodes.filter(n=>!["pivot","copy"].includes(n.type));
 entries.sort((a,b)=>{const facts=x=>x.rows.reduce((z,v)=>z+lib.population(v),0)/2+lib.population(x.marks);return facts(a)-facts(b)||a.id-b.id});
 for(const node of entries){
  counts.terminals++;lastHit=null;
  if(lib.explorePaths(node.rows,21,limits.lookup??16,p=>index.lookup(node.rows,node.marks,p))){counts.covered++;continue}
  const rows=node.rows.slice();let marks=node.marks;
  function closes(test,mask){counts.candidate_drops++;return propagate(test,mask,lib).type!=="open"}
  const items=[];for(let u=0;u<21;u++)if(marks&(1<<u))items.push(["mark",u]);
  for(let v=0;v<21;v++)for(let u=0;u+1<v;u++)if(rows[u]&(1<<v))items.push(["edge",u,v]);
  for(const [type,u,v] of items){
   if(type==="mark"){const next=marks&~(1<<u);if(closes(rows,next)){marks=next;counts.deleted_marks++}}
   else{rows[u]^=1<<v;rows[v]^=1<<u;if(closes(rows,marks))counts.deleted_chords++;else{rows[u]^=1<<v;rows[v]^=1<<u}}
  }
  const exact=lib.canonical(rows,marks,21);if(seen.has(exact.key)){counts.covered++;continue}
  const edits=[];const result=propagate(rows,marks,lib,{},e=>edits.push(e.kind==="mark"?2*e.u:1+2*(e.u+32*e.v)));
  if(result.type==="open")throw Error("open core");
  const c={id:bank.length,source:node.id,rows,marks,edits,type:result.type,u:result.u,v:result.v};
  seen.set(exact.key,c.id);bank.push(c);index.remember(rows,marks,identity);
  counts.total_chords+=rows.reduce((z,v)=>z+lib.population(v),0)/2-20;counts.total_marks+=lib.population(marks);
 }
 delete counts.traceReuse;return {bank,counts}
}
function searchUsingCores(primitives,options={}){
 const order=21,{population,admissible,insertEdge,canonical,embedding,positiveIndex,explorePaths}=primitives;
 const identity=Array.from({length:order},(_,i)=>i),full=(1<<order)-1,rowsOf=new WeakMap,known=new Map,nodes=[];
 const counts={nodes:0,pivots:0,copies:0,positive_reuses:0,isomorphisms:0,terminal:0,forced_marks:0,forced_edges:0,max_depth:0,branch_edges:0,branch_marks:0};
 const index=positiveIndex(order,counts),coreIDs=new WeakMap,coreCount={positive_reuses:0},cores=positiveIndex(order,coreCount),uses=new Map;let querying=-1;
 for(const core of options.cores||[]){coreIDs.set(core.rows,core.id);cores.remember(core.rows,core.marks,identity)}
 coreCount.traceReuse=(old,image)=>{const id=coreIDs.get(old.rows);if(!Number.isInteger(id))throw Error("unknown lemma");const n=nodes[querying];n.type="lemma";n.core=id;n.image=image.slice();uses.set(id,(uses.get(id)??0)+1)};
 function reuse(old,image){const ref=rowsOf.get(old.rows)?.get(old.marked);if(!Number.isInteger(ref)||ref>=querying||nodes[querying].type)throw Error("bad prior");
  nodes[querying].type="copy";nodes[querying].prior=ref;nodes[querying].image=image.slice();counts.copies++}
 counts.traceReuse=reuse;
 function visit(original,seed,depth){
  const id=nodes.length,node={id,rows:original.slice(),marks:seed,edits:[]};nodes.push(node);counts.nodes++;counts.max_depth=Math.max(counts.max_depth,depth);
  const exact=canonical(original,seed,order),q=known.get(exact.key);querying=id;
  if(q){const image=[];exact.labels.forEach((v,i)=>image[q.labels[i]]=v);if(!embedding(q,original,seed,image,order))throw Error("bad isomorphism");reuse(q,image);counts.isomorphisms++;return id}
  if(explorePaths(original,order,options.reference??28,path=>index.lookup(original,seed,path)))return id;
  if(explorePaths(original,order,options.coreRotation??16,path=>cores.lookup(original,seed,path)))return id;
  const rows=original.slice();let marked=seed;
  const res=propagateGraph(original,seed,primitives,{},edit=>{
   if(edit.kind==="mark"){marked|=1<<edit.u;node.edits.push(2*edit.u);counts.forced_marks++}
   else{rows[edit.u]|=1<<edit.v;rows[edit.v]|=1<<edit.u;node.edits.push(1+2*(edit.u+32*edit.v));counts.forced_edges++}
  });
  function remember(){let marks=rowsOf.get(original);if(!marks){marks=new Map;rowsOf.set(original,marks)}marks.set(seed,id);
   known.set(exact.key,{rows:original,marked:seed,labels:exact.labels});index.remember(original,seed,identity);return id}
  if(res.type!=="open"){node.type=res.type;node.u=res.u;node.v=res.v;counts.terminal++;return remember()}
  const degree=rows.map(population);let high=0,near=0,ends=0;
  for(let v=0;v<order;v++){if(degree[v]>=4){high|=1<<v;near|=rows[v]}if(marked&(1<<v))near|=rows[v]}
  let banned=0;for(let v=0;v<order;v++)if(((marked&(1<<v))&&degree[v]>=2)||(degree[v]>=3&&(near&(1<<v))))banned|=1<<v;
  if(options.all)ends=full;else explorePaths(rows,order,options.rotation??512,p=>{ends|=(1<<p[0])|(1<<p[order-1]);return false});
  function pick(vertices){let best=null;for(let bs=vertices;bs;bs&=bs-1){const bit=bs&-bs,u=31-Math.clz32(bit);if(marked&bit||degree[u]>=3)continue;
    const edges=admissible(rows,u)&~banned,mark=degree[u]===2&&population(marked)<2&&!(rows[u]&(marked|high));
    const count=population(edges)+Number(mark);
    if(!best||count<best.count)best={u,edges,mark,count};if(!count)break}return best}
  const best=pick(ends)??pick(full&~ends);if(!best)throw Error("surviving complete counterexample");
  node.type="pivot";node.u=best.u;node.children=[];counts.pivots++;
  if(best.mark){node.children.push(visit(rows,marked|(1<<best.u),depth+1));counts.branch_marks++}
  for(let t=best.edges;t;t&=t-1){const v=31-Math.clz32(t&-t);node.children.push(visit(insertEdge(rows,best.u,v),marked,depth+1));counts.branch_edges++}
  return remember()
 }
 let rows=Array(order).fill(0);for(let i=1;i<order;i++)rows=insertEdge(rows,i-1,i);visit(rows,0,0);delete counts.traceReuse;return {nodes,counts,uses:[...uses],lemmas:coreCount.positive_reuses};
}

function verifyWithCores(tree,cores){
 const report={nodes:tree.nodes.length,checked_rows:0,reverse_path_queries:0,verified_edits:0,edge_insertions:0,mark_insertions:0,checked_pivots:0,checked_copies:0,verified_terminals:0,by_reason:{},max_steps:0};
 const pop=m=>{let k=0;for(;m;m&=m-1)k++;return k},visited=new Set,closed=new Set;
 function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i])}
 function walk(id){
  if(visited.has(id))throw Error("duplicate or circular tree edge");visited.add(id);
  const b=tree.nodes[id];
  if(!b||b.id!==id||b.rows.length!==21)throw Error("malformed board");
  if(b.type==="copy"||b.type==="lemma"){
   if((b.type==="copy"&&!closed.has(b.prior))||b.edits.length)throw Error("illegal dependency");
   const src=b.type==="lemma"?cores[b.core]:tree.nodes[b.prior],im=b.image;
   if(!src)throw Error("unknown certified lemma");
   if(im.length!==21||new Set(im).size!==21||im.some(n=>n<0||n>=21))throw Error("non-permutation");
   for(let u=0;u<21;u++){if((src.marks&(1<<u))&&!(b.marks&(1<<im[u])))throw Error("missing mark");
    for(let v=0;v<21;v++)if((src.rows[u]&(1<<v))&&!(b.rows[im[u]]&(1<<im[v])))throw Error("missing edge")}
   report.checked_copies++;
  }else{
    const evidence=b.edits.map(k=>k%2?{kind:"edge",u:((k-1)/2)%32,v:Math.floor((k-1)/64)}:{kind:"mark",u:k/2});
    verify(b,{...b,evidence});
    if(b.type==="pivot")for(const c of b.children)walk(c)
  }
  closed.add(id)
 }
 function verify(b,d){
  const n=b.rows.length,rows=b.rows.slice();let marks=b.marks;const allowedCache=new Map;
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
  if(d.type==="pivot"){
   const u=d.u,degree=rows.map(pop),potential=upper(u);
   if((marks&(1<<u))||degree[u]>=3)throw Error("illegal pivot");
   let hi=0;for(let i=0;i<n;i++)if(degree[i]>=4)hi|=1<<i;
   const choices=[];
   if(degree[u]===2&&pop(marks)<2&&!(rows[u]&(marks|hi)))choices.push({rows,marks:marks|(1<<u)});
   for(let v=0;v<n;v++)if((potential&(1<<v))&&!(rows[u]&(1<<v))){const after=rows.slice();after[u]|=1<<v;after[v]|=1<<u;choices.push({rows:after,marks})}
   if(choices.length!==b.children.length)throw Error("lost a legal child at "+b.id);
   for(const [k,c] of choices.entries()){const child=tree.nodes[b.children[k]];if(!child||child.marks!==c.marks||JSON.stringify(child.rows)!==JSON.stringify(c.rows))throw Error("wrong child board at "+b.id)}
   report.checked_pivots++;return;
  }
  let valid=false;
  if(d.type==="short")valid=pop(upper(d.u))<lower(d.u);
  if(d.type==="three")valid=pop(marks)>2;
  if(d.type==="adjacent")valid=Boolean((marks&(1<<d.u))&&(marks&(1<<d.v))&&(rows[d.u]&(1<<d.v)));
  if(d.type==="high")valid=Boolean((marks&(1<<d.u))&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(d.type==="adjacentHigh")valid=Boolean(pop(rows[d.u])>=4&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(!valid)throw Error("invalid terminal reason "+b.id);report.by_reason[d.type]=(report.by_reason[d.type]??0)+1;report.max_steps=Math.max(report.max_steps,operations.length);
  report.verified_terminals++
 }

 const base=Array.from({length:21},(_,i)=>(i?1<<(i-1):0)|(i<20?1<<(i+1):0));
 if(!same(tree.nodes[0].rows,base)||tree.nodes[0].marks!==0)throw Error("wrong path root");
 const certified=new Set(tree.nodes.filter(n=>n.type==="lemma").map(n=>n.core));
 for(const i of certified){const c=cores[i],evidence=c.edits.map(k=>k%2?{kind:"edge",u:((k-1)/2)%32,v:Math.floor((k-1)/64)}:{kind:"mark",u:k/2});
  verify(c,{...c,evidence})}
 report.certified_lemmas=certified.size;
 walk(0);if(closed.size!==tree.nodes.length)throw Error("unreachable table");return report
}

const lib={...physical,...refs};
const raw=searchForcedSpanning(lib);
const {bank,counts}=learnCores(raw,lib,propagateGraph);
const results={};
for(const [name,set] of [["all",bank],["128",bank.slice(0,128)]]) {
  const tree=searchUsingCores(lib,{cores:set});
  const used=tree.uses.sort((a,b)=>b[1]-a[1]);
  results[name]={nodes:tree.nodes.length,counts:tree.counts,verified:verifyWithCores(tree,set),lemmas:tree.lemmas,sizes:used.length,top:used.slice(0,10)};
}
writeFileSync(output,JSON.stringify({bank:bank.length,counts,results,sample:bank.slice(0,4)},null,2)+'\n');
