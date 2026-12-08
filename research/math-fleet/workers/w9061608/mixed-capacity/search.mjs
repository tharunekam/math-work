import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||order<3||order>20)throw Error('usage: node search.mjs W402_COMPLETE_DIRECTORY ORDER OUT_LEAN_OR_JSON');
const base=pathToFileURL(resolve(dir)+'/');
const physical=await import(new URL('physical.mjs',base)), refs=await import(new URL('reference-index.mjs',base));
function propagateGraph(startRows,startMarks,lib,limits={},observer){
 const n=startRows.length,all=(1<<n)-1,rows=startRows.slice();let supports=null;let forced=startMarks,totalEdges=0,steps=0,round=0;const pop=lib.population,adm=lib.admissible;
 const ord=(m)=>31-Math.clz32(m&-m);
 while(true){
  if(++round>n*n)throw Error("nonterminating propagation");
  const deg=rows.map(pop);let high=0,neighborsHigh=0,neighborsForced=0;
  for(let u=0;u<n;u++){if(deg[u]>=4){high|=1<<u;neighborsHigh|=rows[u]}if(forced&(1<<u))neighborsForced|=rows[u]}
  if(!supports){supports=Array(n).fill(null);lib.explorePaths(rows,limits.order,limits.rotations??32,p=>{
    const r=p.at(-1),l=p[0];if(!supports[r])supports[r]=p.slice();if(!supports[l])supports[l]=p.slice().reverse();return false})}
  const result=(type,u=-1,v=-1)=>({type,u,v,forced,steps,totalEdges,round,support:type==="short"?supports[u]:null});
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
   const cap=deg[u]+pop(available)+(supports[u]?0:21-n);
   if(cap<floor)return result("short",u);
   if(cap===2&&!(forced&bit))newMarks.push(u);
   if(cap===floor&&available)options.push([u,available,floor]);
  }
  if(newMarks.length){
   for(const u of newMarks){forced|=1<<u;steps++;observer?.({kind:"mark",u,support:supports[u]})}continue
  }
  if(!options.length||totalEdges>=(limits.edges??128))return result("open");
  // A tight row contains only genuine neighbors. Extend one edge at a time,
  // then recompute the geometric bounds against the newly certified graph.
  const [u,available,floor]=options[0],v=ord(available);
  if(rows[u]&(1<<v))throw Error("already set");
  observer?.({kind:"edge",u,v,floor,support:supports[u]});supports=null;rows[u]|=1<<v;rows[v]|=1<<u;totalEdges++;steps++;
 }
}
function searchMixed(primitives,order,options={}){
 const {population,admissible,insertEdge,canonical,embedding,positiveIndex,explorePaths}=primitives;
 const identity=Array.from({length:order},(_,i)=>i),full=(1<<order)-1,rowsOf=new WeakMap,known=new Map,nodes=[];
 const counts={nodes:0,pivots:0,copies:0,positive_reuses:0,isomorphisms:0,terminal:0,forced_marks:0,forced_edges:0,max_depth:0,branch_edges:0,branch_marks:0};
 const index=positiveIndex(order,counts);let querying=-1;
 function reuse(old,image){const ref=rowsOf.get(old.rows)?.get(old.marked);if(!Number.isInteger(ref)||ref>=querying||nodes[querying].type)throw Error("bad prior");
  nodes[querying].type="copy";nodes[querying].prior=ref;nodes[querying].image=image.slice();counts.copies++}
 counts.traceReuse=reuse;
 function visit(original,seed,depth){
  const id=nodes.length,node={id,rows:original.slice(),marks:seed,edits:[],certificates:[]};if(nodes.length>=(options.limit??150000))throw Error('node limit '+order);nodes.push(node);counts.nodes++;counts.max_depth=Math.max(counts.max_depth,depth);
  const exact=canonical(original,seed,order),q=known.get(exact.key);querying=id;
  if(q){const image=[];exact.labels.forEach((v,i)=>image[q.labels[i]]=v);if(!embedding(q,original,seed,image,order))throw Error("bad isomorphism");reuse(q,image);counts.isomorphisms++;return id}
  if(explorePaths(original,order,options.reference??28,path=>index.lookup(original,seed,path)))return id;
  const rows=original.slice();let marked=seed;
  const res=propagateGraph(original,seed,primitives,{order},edit=>{
   node.certificates.push(edit.support);
   if(edit.kind==="mark"){marked|=1<<edit.u;node.edits.push(2*edit.u);counts.forced_marks++}
   else{rows[edit.u]|=1<<edit.v;rows[edit.v]|=1<<edit.u;node.edits.push(1+2*(edit.u+32*edit.v));counts.forced_edges++}
  });
  function remember(){let marks=rowsOf.get(original);if(!marks){marks=new Map;rowsOf.set(original,marks)}marks.set(seed,id);
   known.set(exact.key,{rows:original,marked:seed,labels:exact.labels});index.remember(original,seed,identity);return id}
  if(res.type!=="open"){node.type=res.type;node.u=res.u;node.v=res.v;node.support=res.support;counts.terminal++;return remember()}
  const degree=rows.map(population),witnesses=Array(rows.length).fill(null);let high=0,near=0,ends=0;
  for(let v=0;v<rows.length;v++){if(degree[v]>=4){high|=1<<v;near|=rows[v]}if(marked&(1<<v))near|=rows[v]}
  let banned=0;for(let v=0;v<rows.length;v++)if(((marked&(1<<v))&&degree[v]>=2)||(degree[v]>=3&&(near&(1<<v))))banned|=1<<v;
  explorePaths(rows,order,options.rotation??512,p=>{ends|=(1<<p[0])|(1<<p[order-1]);witnesses[p[0]]??=p.slice().reverse();witnesses[p[order-1]]??=p.slice();return false});
  function pick(vertices){let best=null;for(let bs=vertices;bs;bs&=bs-1){const bit=bs&-bs,u=31-Math.clz32(bit);if(marked&bit||degree[u]>=3)continue;
    const fresh=rows.length<21&&!(bit&ends),old=admissible(rows,u)&~banned;
    const edges=bit&ends?old&full:u>=order?old&~ends:old,mark=degree[u]===2&&population(marked)<2&&!(rows[u]&(marked|high));
    const count=population(edges)+Number(mark)+Number(fresh);
    if(!best||count<best.count)best={u,edges,mark,count,fresh};if(!count)break}return best}
  const best=pick(ends)??pick(((1<<rows.length)-1)&~ends);if(!best)throw Error("surviving complete counterexample");
  node.type="pivot";node.u=best.u;node.children=[];node.paths=best.u>=order?witnesses.filter(Boolean):(witnesses[best.u]?[witnesses[best.u]]:[]);counts.pivots++;
  if(best.mark){node.children.push(visit(rows,marked|(1<<best.u),depth+1));counts.branch_marks++}
  for(let t=best.edges;t;t&=t-1){const v=31-Math.clz32(t&-t);node.children.push(visit(insertEdge(rows,best.u,v),marked,depth+1));counts.branch_edges++}
  if(best.fresh){node.children.push(visit(insertEdge(rows,best.u,rows.length),marked,depth+1));counts.fresh=(counts.fresh??0)+1}
  return remember()
 }
 let rows=Array(order).fill(0);for(let i=1;i<order;i++)rows=insertEdge(rows,i-1,i);visit(rows,0,0);delete counts.traceReuse;return {nodes,counts};
}
function verifyFreshMixed(tree,order){
 const report={nodes:tree.nodes.length,checked_rows:0,reverse_path_queries:0,verified_edits:0,edge_insertions:0,mark_insertions:0,checked_pivots:0,checked_copies:0,verified_terminals:0,by_reason:{},max_steps:0};
 const pop=m=>{let k=0;for(;m;m&=m-1)k++;return k},visited=new Set,closed=new Set;
 function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i])}
 function walk(id){
  if(visited.has(id))throw Error("duplicate or circular tree edge");visited.add(id);
  const b=tree.nodes[id];
  if(!b||b.id!==id||(b.rows.length<order||b.rows.length>21))throw Error("malformed board");
  if(b.type==="copy"){
   if(!closed.has(b.prior)||b.edits.length)throw Error("illegal copy dependency");
   const src=tree.nodes[b.prior],im=b.image;
   if(im.length!==src.rows.length||new Set(im).size!==im.length||im.some((n,i)=>n<0||n>=b.rows.length||(i<order)!==(n<order)))throw Error("non-permutation");
   for(let u=0;u<src.rows.length;u++){if((src.marks&(1<<u))&&!(b.marks&(1<<im[u])))throw Error("missing mark");
    for(let v=0;v<src.rows.length;v++)if((src.rows[u]&(1<<v))&&!(b.rows[im[u]]&(1<<im[v])))throw Error("missing edge")}
   report.checked_copies++;
  }else{
    const evidence=b.edits.map(k=>k%2?{kind:"edge",u:((k-1)/2)%32,v:Math.floor((k-1)/64)}:{kind:"mark",u:k/2});
    if(evidence.length!==b.certificates.length)throw Error('mismatched path counts');evidence.forEach((e,i)=>e.support=b.certificates[i]);verify(b,{...b,evidence});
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
  function allowance(u,p){
   if(!p){report.unnamed_rows=(report.unnamed_rows??0)+1;return 21-n}
   if(p.length!==order||new Set(p).size!==order||p.at(-1)!==u||p.some(v=>v<0||v>=order))throw Error("invalid endpoint path");
   for(let i=1;i<p.length;i++)if(!(rows[p[i-1]]&(1<<p[i])))throw Error("spurious path edge");
   report.certified_endpoints=(report.certified_endpoints??0)+1;return 0
  }
  const operations=[];
  for(const step of d.evidence){
   const u=step.u,possible=upper(u),add=allowance(u,step.support);
   if(step.kind==="mark"){if(pop(possible)+add>2)throw Error("unsupported degree-two mark");marks|=1<<u;operations.push(2*u);report.mark_insertions++}
   else{const v=step.v;if(pop(possible)+add>lower(u)||!(possible&(1<<v))||rows[u]&(1<<v))throw Error("edge not forced");
    rows[u]|=1<<v;rows[v]|=1<<u;allowedCache.clear();operations.push(1+2*(u+32*v));report.edge_insertions++}
   report.verified_edits++
  }
  if(d.type==="pivot"){
   const u=d.u,degree=rows.map(pop),potential=upper(u);
   if((marks&(1<<u))||degree[u]>=3)throw Error("illegal pivot");
   let hi=0;for(let i=0;i<n;i++)if(degree[i]>=4)hi|=1<<i;
   let endpoints=0;for(const path of b.paths){allowance(path.at(-1),path);endpoints|=(1<<path[0])|(1<<path.at(-1))}
   const choices=[];
   if(degree[u]===2&&pop(marks)<2&&!(rows[u]&(marks|hi)))choices.push({rows,marks:marks|(1<<u)});
   for(let v=0;v<n;v++)if((potential&(1<<v))&&!(rows[u]&(1<<v))&&(!(endpoints&(1<<u))||v<order)&&(!(endpoints&(1<<v))||u<order)){const after=rows.slice();after[u]|=1<<v;after[v]|=1<<u;choices.push({rows:after,marks})}
   if(n<21&&!(endpoints&(1<<u))){const after=rows.slice();after.push(1<<u);after[u]|=1<<n;choices.push({rows:after,marks})}
   if(choices.length!==b.children.length)throw Error("lost a legal child at "+b.id);
   for(const [k,c] of choices.entries()){const child=tree.nodes[b.children[k]];if(!child||child.marks!==c.marks||JSON.stringify(child.rows)!==JSON.stringify(c.rows))throw Error("wrong child board at "+b.id)}
   report.checked_pivots++;return;
  }
  let valid=false;
  if(d.type==="short")valid=pop(upper(d.u))+allowance(d.u,d.support)<lower(d.u);
  if(d.type==="three")valid=pop(marks)>2;
  if(d.type==="adjacent")valid=Boolean((marks&(1<<d.u))&&(marks&(1<<d.v))&&(rows[d.u]&(1<<d.v)));
  if(d.type==="high")valid=Boolean((marks&(1<<d.u))&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(d.type==="adjacentHigh")valid=Boolean(pop(rows[d.u])>=4&&pop(rows[d.v])>=4&&(rows[d.u]&(1<<d.v)));
  if(!valid)throw Error("invalid terminal reason "+b.id);report.by_reason[d.type]=(report.by_reason[d.type]??0)+1;report.max_steps=Math.max(report.max_steps,operations.length);
  report.verified_terminals++
 }

 const base=Array.from({length:order},(_,i)=>(i?1<<(i-1):0)|(i<order-1?1<<(i+1):0));
 if(!same(tree.nodes[0].rows,base)||tree.nodes[0].marks!==0)throw Error("wrong path root");
 walk(0);if(closed.size!==tree.nodes.length)throw Error("unreachable table");return report
}
function exportRoot(tree,order){
 const list=x=>"["+x.join(",")+"]",exposed=x=>x?"["+list(x.slice(0,-1))+"]":"[]",fin=x=>"⟨"+x+",by decide⟩",hex=x=>"0x"+x.toString(16),word=p=>p.reduceRight((h,x)=>(h<<5n)+BigInt(x),0n);
 const lines=["namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed"+order,"open W402.LongestPath.Fixed.LocalCertificate",""];
 for(const b of tree.nodes){const edges=b.rows.reduce((v,r,i)=>v+(BigInt(r)<<BigInt(i*22)),0n);lines.push(`private def b${b.id} : PackedBoard := ⟨${b.rows.length},${hex(edges)},${b.marks}⟩`)}
 const emitted=new Set();
 function visit(id){if(emitted.has(id))return;const x=tree.nodes[id];for(const c of x.children??[])visit(c);if(x.type==="copy")visit(x.prior);
  lines.push("",`private theorem x${id} : Excluded ${order} b${id} := by`);let current="b"+id;
  for(const [i,edit] of x.edits.entries()){const v=edit%2?((edit-1)/2)%32:edit/2,paths=exposed(x.certificates[i]);
   if(edit%2){const w=Math.floor((edit-1)/64);lines.push(`  apply mixed_edge_step ${order} ${current} (by decide) ${fin(v)} ${fin(w)} ${paths} (by decide +kernel) (by decide +kernel)`);current="("+current+".addOld "+v+" "+w+")"}
   else{lines.push(`  apply mixed_mark_step ${order} ${current} ${fin(v)} ${paths} (by decide +kernel)`);current="("+current+".confirmTwo "+v+")"}
  }
  const s=`${order} ${current}`;
  if(x.type==="short")lines.push(`  exact mixed_short_row ${s} ${fin(x.u)} ${exposed(x.support)} (by decide +kernel)`);
  else if(x.type==="three")lines.push(`  exact many_marks ${s} (by decide +kernel)`);
  else if(x.type==="high"||x.type==="adjacent"||x.type==="adjacentHigh")lines.push(`  exact ${{high:"marked_near_large",adjacent:"adjacent_marks",adjacentHigh:"adjacent_large"}[x.type]} ${s} ${fin(x.u)} ${fin(x.v)} (by decide +kernel) (by decide +kernel) (by decide +kernel)`);
  else if(x.type==="copy")lines.push(`  exact copy ${order} b${x.prior} ${current} ${hex(word(x.image))} (by decide +kernel) x${x.prior}`);
  else if(x.type==="pivot"){const paths="["+x.paths.map(list).join(",")+"]",children="["+x.children.map(n=>"b"+n).join(",")+"]";
   lines.push(`  apply split ${s} ${fin(x.u)} ${paths} (by decide +kernel) ${children} (by decide +kernel)`);
   lines.push(`  exact ${x.children.reduceRight((r,c)=>"⟨x"+c+","+r+"⟩","True.intro")}`)
  }else throw Error("unexpected terminal "+x.type);emitted.add(id)
 }
 visit(0);lines.push("",`theorem root_excluded : Excluded ${order} (PackedBoard.pack (pathDiagram ${order})) := by`,`  change Excluded ${order} b0`,`  exact x0`,"",`end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed${order}`,"");return lines.join("\n")
}
const tree=searchMixed({...physical,...refs},order),report=verifyFreshMixed(tree,order);
const paths=new Set(tree.nodes.flatMap(b=>[b.support,...b.certificates,...(b.paths??[])]).filter(Boolean).map(p=>p.join(',')));
const result={order,physical:tree.counts,independent:report,distinct_paths:paths.size};
if(output.endsWith('.lean'))writeFileSync(output,'import MixedCapacity\n\n'+exportRoot(tree,order));else writeFileSync(output,JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result));
