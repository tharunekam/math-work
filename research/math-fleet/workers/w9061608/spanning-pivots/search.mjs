import {writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const [directory,output]=process.argv.slice(2);
if(!output)throw Error('usage: node search.mjs W402_COMPLETE_DIR OUTPUT');
const root=pathToFileURL(resolve(directory)+'/');
const physical=await import(new URL('physical.mjs',root));
const references=await import(new URL('reference-index.mjs',root));
const {verifyDirect}=await import(new URL('direct/verify.mjs',root));
const {packWire,unpackWire}=await import(new URL('direct/packed/wire.mjs',root));
const {compactBank,expandBank}=await import(new URL('direct/packed/permutations.mjs',root));
function searchSpanning(order,primitives,options={}){
 const {population,insertEdge,canonical,embedding,positiveIndex,explorePaths,admissible}=primitives;
 if(order!==21)throw Error("this spanning certificate applies only to order 21");
 const full=(1<<order)-1,identity=Array.from({length:order},(_,v)=>v);
 const rowsOf=new WeakMap,known=new Map,events=[],counter={order,nodes:0,pivots:0,copies:0,positive_reuses:0,isomorphisms:0,dead_ends:0,admissible_rows:0,max_depth:0};
 const index=positiveIndex(order,counter);let current=-1;
 function reuse(prior,image){
  const id=rowsOf.get(prior.rows)?.get(prior.marked);
  if(!Number.isInteger(id)||id>=current||events[current])throw Error("unclosed prior node");
  events[current]={prior:id,image:image.slice()};counter.copies++;
 }
 counter.traceReuse=reuse;
 function visit(rows,marked,depth){
  const id=events.length;events.push(null);current=id;counter.nodes++;counter.max_depth=Math.max(counter.max_depth,depth);
  const degrees=rows.map(population);let high=0,highNeighbors=0,markNeighbors=0;
  for(let i=0;i<order;i++){if(degrees[i]>=4){high|=1<<i;highNeighbors|=rows[i]}if(marked&(1<<i))markNeighbors|=rows[i]}
  if((high&highNeighbors)||(marked&highNeighbors))throw Error("unexpected contradictory high adjacency");
  const iso=canonical(rows,marked,order),q=known.get(iso.key);
  if(q){const image=[];iso.labels.forEach((v,i)=>image[q.labels[i]]=v);
   if(!embedding(q,rows,marked,image,order))throw Error("nonisomorphism");reuse(q,image);counter.isomorphisms++;return}
  if(explorePaths(rows,order,options.reference??28,p=>index.lookup(rows,marked,p)))return;
  let blocked=marked;
  for(let i=0;i<order;i++)if(degrees[i]>=3&&((markNeighbors|highNeighbors)&(1<<i)))blocked|=1<<i;
  let best=null;
  const vertices=options.reverse?identity.toReversed():identity;
  for(const u of vertices){
   if(marked&(1<<u)||degrees[u]>=3)continue;
   const choices=admissible(rows,u)&~blocked;counter.admissible_rows++;
   const mark=degrees[u]===2&&population(marked)<2&&!(rows[u]&(marked|high));
   const count=population(choices)+Number(mark);
   if(!best||count<best.count||(count===best.count&&options.tie==="far"&&Math.min(u,order-1-u)>Math.min(best.u,order-1-best.u)))best={u,choices,mark,count};
   if(!count)break;
  }
  if(!best)throw Error("graph survived all degree and cycle restrictions");
  const {u,choices,mark}=best;events[id]={pivot:u,paths:[]};counter.pivots++;
  if(!best.count)counter.dead_ends++;
  if(mark)visit(rows,marked|(1<<u),depth+1);
  for(let bits=choices;bits;bits&=bits-1){const b=bits&-bits,v=31-Math.clz32(b);visit(insertEdge(rows,u,v),marked,depth+1)}
  let byMark=rowsOf.get(rows);if(!byMark){byMark=new Map;rowsOf.set(rows,byMark)}byMark.set(marked,id);
  known.set(iso.key,{rows,marked,labels:iso.labels});index.remember(rows,marked,identity);
 }
 let base=Array(order).fill(0);for(let i=1;i<order;i++)base=insertEdge(base,i-1,i);
 visit(base,0,0);delete counter.traceReuse;
 if(events.some(x=>!x))throw Error("missing proof instruction");return {events,counter}
}
function spanningWire(events){
 const wire=[],bank=[],ids=new Map;
 function nat(n){do{const b=n%128;n=Math.floor(n/128);wire.push(b+(n?128:0))}while(n)}
 function row(perm){const k=perm.join(",");if(ids.has(k))return ids.get(k);const id=ids.size;ids.set(k,id);bank.push(perm.length);let word=0,bits=0;
  for(const x of perm){word|=x<<bits;bits+=5;while(bits>=8){bank.push(word&255);word>>>=8;bits-=8}}if(bits)bank.push(word);return id}
 events.forEach((b,i)=>{if(b.prior!==undefined){wire.push(23);nat(i-b.prior);nat(row(b.image))}else wire.push(2+b.pivot)});
 return {wire:Uint8Array.from(wire),bank:Uint8Array.from(bank),witnesses:ids.size}
}
const proof=searchSpanning(21,{...physical,...references}),raw=spanningWire(proof.events);
const wire=packWire(raw.wire),bank=compactBank(21,raw.bank);
const check=verifyDirect(21,unpackWire(wire),expandBank(21,bank));
if(check.nodes!==proof.counter.nodes||check.embeddings!==proof.counter.copies)throw Error('search/replay disagreement');
writeFileSync(output,JSON.stringify({order:21,wire:Buffer.from(wire).toString('base64'),bank:Buffer.from(bank).toString('base64')})+'\n');
console.log(JSON.stringify({search:proof.counter,replay:check},null,2));
