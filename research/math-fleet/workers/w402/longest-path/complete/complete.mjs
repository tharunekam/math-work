import { population, insertEdge, checkOrder, explorePaths, admissible, verifyAdmissible } from './physical.mjs';
import { embedding, canonical, positiveIndex } from './reference-index.mjs';
import { pathToFileURL } from 'node:url';

export function classify(order, options={}) {
  if(order<3 || order>21)throw Error('maximum path order outside the proved interval');
  const limits={rotation:512,reference:28,...options};
  const counter={order,nodes:0,rotations:0,positive_reuses:0,isomorphisms:0,
    pivots:0,admissible_rows:0,reverse_checked_rows:0,explicit_close:0,leaves:0};
  const identity=Array.from({length:order},(_,i)=>i), serial=new Map();
  const references=positiveIndex(order,counter), pathBits=(1<<order)-1;
  let fail=null, nextId=0, currentId=0;
  const before=new WeakMap(), output=[];
  function varint(x) {
    while(x>=128n) {output.push(128+Number(x%128n));x/=128n;}
    output.push(Number(x));
  }
  let pathIndex=0;
  function recordUse(prior,_image,isomorphic=false) {
    const prev=before.get(prior.rows)?.get(prior.marked);
    if(!Number.isInteger(prev) || prev>=currentId)throw Error('non-backward trace reference');
    output.push(isomorphic?23:24+pathIndex);
    varint(BigInt(currentId-prev));
  }
  if(options.trace)counter.traceReuse=recordUse;
  function visit(rows,marked) {
    counter.nodes++;
    const id=nextId++; currentId=id;
    let high=0,markedNeighbor=0,highNeighbor=0;
    const degree=rows.map(population);
    for(let v=0;v<rows.length;v++) {
      if(degree[v]>=4) {high|=1<<v;highNeighbor|=rows[v];}
      if(marked&(1<<v))markedNeighbor|=rows[v];
    }
    if((high&highNeighbor) || (marked&highNeighbor)) {counter.explicit_close++;if(options.trace)output.push(1);return true;}
    const exact=canonical(rows,marked,order), prior=serial.get(exact.key);
    if(prior) {
      const map=[];
      exact.labels.forEach((newVertex,i)=>{map[prior.labels[i]]=newVertex;});
      if(!embedding(prior,rows,marked,map,order))throw Error('invalid graph isomorphism');
      if(options.trace)recordUse(prior,map,true);
      counter.isomorphisms++;return true;
    }
    const remember=()=>{
      if(options.trace) {
        if(!before.has(rows))before.set(rows,new Map());
        before.get(rows).set(marked,id);
      }
      serial.set(exact.key,{rows,marked,labels:exact.labels});
      references.remember(rows,marked,identity);
      return true;
    };
    let ordinal=0;
    if(limits.reference && explorePaths(rows,order,limits.reference,p=>{
      pathIndex=ordinal++;
      if(limits.audit)checkOrder(rows,p,order);
      return references.lookup(rows,marked,p);
    }))return true;
    let exposed=0;
    explorePaths(rows,order,limits.rotation,p=>{
      if(limits.audit)checkOrder(rows,p,order);
      counter.rotations++;
      exposed|=(1<<p[0])|(1<<p[order-1]);
      return false;
    });
    for(let bits=exposed;bits;bits&=bits-1) {
      const v=31-Math.clz32(bits&-bits);
      if(rows[v]&~pathBits){counter.explicit_close++;if(options.trace)output.push(1);return remember();}
    }
    let restricted=marked;
    for(let v=0;v<rows.length;v++)if(degree[v]>=3 && ((markedNeighbor|highNeighbor)&(1<<v)))restricted|=1<<v;
    function select(vertices) {
      let best=null;
      for(let bits=vertices;bits;bits&=bits-1) {
        const bit=bits&-bits,u=31-Math.clz32(bit);
        if((marked&bit) || degree[u]>=3)continue;
        const oldMask=admissible(rows,u);
        counter.admissible_rows++;
        if(limits.audit==='all' || limits.audit==='sample' && counter.admissible_rows%997===1) {
          verifyAdmissible(rows,u,oldMask);counter.reverse_checked_rows++;
        }
        const canMark=degree[u]===2 && population(marked)<2 && !(rows[u]&(marked|high));
        const fresh=!(exposed&bit) && rows.length<21;
        let choices=oldMask&~restricted;
        if(bit&exposed)choices&=pathBits;
        if(u>=order)choices&=~exposed;
        const count=population(choices)+Number(canMark)+Number(fresh);
        if(!best || count<best.count)best={u,choices,canMark,fresh,count};
        if(count===0)break;
      }
      return best;
    }
    const all=(1<<rows.length)-1;
    const best=select(exposed) ?? select(all&~exposed);
    if(!best){fail={order,marked,rows};return false;}
    if(options.trace)output.push(2+best.u);
    if(best.count===0) {counter.leaves++;return remember();}
    counter.pivots++;
    if(best.canMark && !visit(rows,marked|(1<<best.u)))return false;
    for(let choices=best.choices;choices;choices&=choices-1) {
      const v=31-Math.clz32(choices&-choices);
      if(!visit(insertEdge(rows,best.u,v),marked))return false;
    }
    if(best.fresh && !visit(insertEdge(rows,best.u,rows.length),marked))return false;
    return remember();
  }
  let base=Array(order).fill(0);
  for(let v=1;v<order;v++)base=insertEdge(base,v-1,v);
  const complete=visit(base,0);
  delete counter.traceReuse;
  return {complete,counter,unclosed:fail,...(options.trace?{trace:Uint8Array.from(output)}:{})};
}
if(typeof process!=='undefined' && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const a=Number(process.argv[2]??3), b=Number(process.argv[3]??21), audit=process.argv[4]??'sample';
  for(let n=a;n<=b;n++) {
    const read=classify(n,{audit});
    console.log(JSON.stringify(read));
    if(!read.complete)process.exitCode=1;
  }
}
