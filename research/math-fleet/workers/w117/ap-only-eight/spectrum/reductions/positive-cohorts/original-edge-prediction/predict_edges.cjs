#!/usr/bin/env node
"use strict";
const fs = require("node:fs");

function dynamicOriginal(guard,maximumNodes,levels=3) {
  const width=278,edges=[],throughCell=Array.from({length:width},()=>[]);
  for(let d=1;16*d<width;d++)for(let a=0;a+16*d<width;a++)edges.push(Array.from({length:17},(_,i)=>a+i*d));
  edges.push(Array.from({length:15},(_,j)=>261+j));
  for(let edgeId=0;edgeId<edges.length;edgeId++)for(const cell of edges[edgeId])throughCell[cell].push(edgeId);
  const redHits=new Uint8Array(edges.length),available=Uint8Array.from(edges,edgeId=>edgeId.length),bucketWords=Math.ceil(edges.length/32),countBuckets=Array.from({length:18},()=>new Uint32Array(bucketWords));
  for(let edgeId=0;edgeId<edges.length;edgeId++)countBuckets[available[edgeId]][edgeId>>>5]|=1<<(edgeId&31);
  const colors=new Int8Array(width),redCells=[],changes=[],endpointPartners=Array.from({length:width},()=>[]);
  for(let d=1;d<=139;d++) {
    const a=width-2*d,b=width-d;
    endpointPartners[a].push(b);
    endpointPartners[b].push(a)
  }
  // Each change is inverted by restore after finishing one ordered child.
  function forbid(cell) {
    if(colors[cell]===-1)return;
    if(colors[cell]===1)throw Error('chooseRed blocked '+cell);
    colors[cell]=-1;
    changes.push(~cell);
    for(const edgeId of throughCell[cell]) {
      const k=available[edgeId]--,j=edgeId>>>5,m=1<<(edgeId&31);
      if(!redHits[edgeId]) {
        countBuckets[k][j]&=~m;
        countBuckets[k-1][j]|=m
      }
    }
  }
  function chooseRed(cell) {
    if(colors[cell]===1)return;
    if(colors[cell]===-1)throw Error('forbid colored '+cell);
    colors[cell]=1;
    changes.push(cell);
    for(const edgeId of throughCell[cell])if(!redHits[edgeId]++)countBuckets[available[edgeId]][edgeId>>>5]&=~(1<<(edgeId&31));
    for(const y of endpointPartners[cell])forbid(y);
    for(const y of redCells) {
      let a=2*cell-y;
      if(a>=0&&a<width)forbid(a);
      a=2*y-cell;
      if(a>=0&&a<width)forbid(a);
      if(!((cell+y)&1))forbid((cell+y)>>>1)
    }
    redCells.push(cell)
  }
  function restore(s) {
    while(changes.length>s) {
      const q=changes.pop(),cell=q<0?~q:q;
      colors[cell]=0;
      if(q>=0) {
        if(redCells.pop()!==cell)throw Error('undo chooseRed');
        for(const edgeId of throughCell[cell])if(!--redHits[edgeId])countBuckets[available[edgeId]][edgeId>>>5]|=1<<(edgeId&31)
      }else for(const edgeId of throughCell[cell]) {
        const k=available[edgeId]++,j=edgeId>>>5,m=1<<(edgeId&31);
        if(!redHits[edgeId]) {
          countBuckets[k][j]&=~m;
          countBuckets[k+1][j]|=m
        }
      }
    }
  }
  const ordinals=new Uint16Array(maximumNodes);
  let nodes=0,bounded=false,satisfyingRedCells=null;
  const counts={conflicts:0,forced:0,branch:0};
  // Bucket membership counts still-available cells of every unhit original AP.
  function firstOpenEdge() {
    for(let k=0;k<countBuckets.length;k++)for(let j=0;j<bucketWords;j++) {
      const w=countBuckets[k][j];
      if(w)return 32*j+31-Math.clz32(w&-w)
    }
    return -1
  }
  function pop(w) {
    w-=((w>>>1)&0x55555555);
    w=(w&0x33333333)+((w>>>2)&0x33333333);
    return (((w+(w>>>4))&0x0f0f0f0f)*0x01010101)>>>24
  }
  // The estimate is used only to select a row. No speculative coloring enters the proof.
  function estimateSubtree() {
    const before=changes.length;
    let score=0;
    for(let step=0;;step++) {
      const edgeId=firstOpenEdge();
      if(edgeId<0) {
        score=10000000;
        break
      }
      const m=available[edgeId];
      if(!m) {
        score=1+step*.1;
        break
      }
      if(m===1&&step<5) {
        let cell=-1;
        for(const i of edges[edgeId])if(!colors[i]) {
          cell=i;
          break
        }
        if(cell<0)throw Error('prediction state');
        chooseRed(cell);
        continue
      }
      let tight=0;
      for(const w of countBuckets[m])tight+=pop(w);
      score=(m+.3)**3/(1+.06*Math.min(tight,14))+.15*step;
      break
    }
    restore(before);
    return score
  }
  function selectEdge(edgeId) {
    const n0=available[edgeId],candidates=[];
    for(let k=n0;k<=Math.min(17,n0+1);k++) {
      const ids=[];
      for(let j=0;j<bucketWords;j++) {
        let w=countBuckets[k][j];
        while(w) {
          const b=w&-w;
          ids.push(32*j+31-Math.clz32(b));
          w^=b
        }
      }
      if(ids.length<=12)candidates.push(...ids);
      else for(let i=0;i<12;i++)candidates.push(ids[Math.round((ids.length-1)*i/11)])
    }
    let best=edgeId,value=Infinity;
    for(const chosen of candidates) {
      const before=changes.length;
      let estimate=0;
      for(const cell of edges[chosen])if(!colors[cell]) {
        const checkpoint=changes.length;
        chooseRed(cell);
        estimate+=estimateSubtree();
        restore(checkpoint);
        if(estimate>=value)break;
        forbid(cell)
      }
      restore(before);
      if(estimate<value) {
        best=chosen;
        value=estimate
      }
    }
    return best
  }
  // Emit the original one-based AP ordinal and visit viable cells in increasing order.
  function search(depth) {
    if(nodes>=maximumNodes) {
      bounded=true;
      return
    }
    let edgeId=-1;
    outer:for(const bin of countBuckets)for(let j=0;j<bucketWords;j++) {
      const w=bin[j];
      if(w) {
        edgeId=32*j+31-Math.clz32(w&-w);
        break outer
      }
    }
    if(edgeId<0) {
      satisfyingRedCells=redCells.map(cell=>cell+1);
      return
    }
    if(depth<levels&&available[edgeId]>=2)edgeId=selectEdge(edgeId);
    ordinals[nodes++]=edgeId+1;
    const alternatives=available[edgeId];
    if(alternatives===0) {
      counts.conflicts++;
      return
    }
    if(alternatives===1)counts.forced++;
    else counts.branch++;
    const before=changes.length;
    for(const cell of edges[edgeId])if(!colors[cell]) {
      const checkpoint=changes.length;
      chooseRed(cell);
      search(depth+1);
      restore(checkpoint);
      if(bounded||satisfyingRedCells)break;
      forbid(cell)
    }
    restore(before)
  }
  forbid(277);
  forbid(276);
  for(const cell of guard)if(cell<0)forbid(-cell-1);
  for(const cell of guard)if(cell>0)chooseRed(cell-1);
  search(0);
  return{n:nodes,stats:counts,status:satisfyingRedCells?'model':bounded?'bounded':'excluded',model:satisfyingRedCells,tape:satisfyingRedCells||bounded?null:Buffer.from(ordinals.buffer, 0, nodes * 2).toString("base64")}
}

if (require.main === module) {
  const [signed, limit, levels, output] = process.argv.slice(2)
  const guard = JSON.parse(signed)
  const result = dynamicOriginal(guard, Number(limit), Number(levels))
  if (result.tape) fs.writeFileSync(output, Buffer.from(result.tape, "base64"))
  delete result.tape
  process.stdout.write(JSON.stringify(result) + "\n")
}
module.exports = {dynamicOriginal};
