"use strict";

/** A missing point is assigned to its first position in the pivot edge. In
 * that branch all earlier pivot positions are occupied. An intersecting edge
 * can therefore lose eligible omission positions even when it is not hit.
 * This partitions the witness search and gives disjoint-edge packing a
 * stronger bound on the potential omissions.
 */
function checkFirstOmission(board,window,cap,limit,maxStates=Infinity,extraPacking=null) {
  const [a,n]=window;
  const vertices=board.live.filter(i=>i<a||i>=a+n);
  let lo=0,hi=0;
  for(const i of vertices){if(i<32)lo|=1<<i;else hi|=1<<(i-32);}
  const edges=board.minimal.filter(e=>(lo&e.rl)===e.rl&&(hi&e.rh)===e.rh);
  let states=0,packed=0,branches=0,maxDepth=0;
  function visit(current,remaining,lockedLo,lockedHi,depth) {
    states++;if(states>maxStates)throw Error("omission search budget exceeded");maxDepth=Math.max(maxDepth,depth);
    if(remaining<0)return [0];
    if(current.length===0)return null;
    const degree=new Uint16Array(45),rows=[];
    for(const e of current){
      const free=e.right.filter(j=>j<32?!(lockedLo&(1<<j)):!(lockedHi&(1<<(j-32))));
      if(!free.length)return [3,e.a,e.d];
      const r={e,free,rl:e.rl&~lockedLo,rh:e.rh&~lockedHi,score:0};
      for(const j of free)degree[j]++;
      rows.push(r);
    }
    for(const r of rows)for(const j of r.free)r.score+=degree[j];
    rows.sort((x,y)=>x.free.length-y.free.length||x.score-y.score);
    let takenLo=0,takenHi=0;
    const matching=[];
    for(const r of rows){
      if((takenLo&r.rl)||(takenHi&r.rh))continue;
      matching.push([r.e.a,r.e.d]);takenLo|=r.rl;takenHi|=r.rh;
      if(matching.length>remaining){packed++;return [1,matching];}
    }
    if(extraPacking){
      const stronger=extraPacking(rows,remaining+1);
      if(stronger){packed++;return [1,stronger];}
    }
    const shortest=rows[0].free.length;
    let pivot=rows[0];
    for(const r of rows){if(r.free.length!==shortest)break;if(r.score>pivot.score)pivot=r;}
    const children=[];
    for(const j of pivot.free){
      const mask=1<<(j%32),rest=current.filter(e=>j<32?!(e.rl&mask):!(e.rh&mask));
      const child=visit(rest,remaining-1,lockedLo,lockedHi,depth+1);
      if(child===null)return null;
      children.push(child);
      if(j<32)lockedLo|=mask;else lockedHi|=mask;
    }
    branches++;
    return [2,pivot.e.a,pivot.e.d,children];
  }
  const tree=visit(edges,vertices.length-(limit-cap)-1,0,0,0);
  return {tree,states,packed,branches,maxDepth,live:vertices.length,edges:edges.length};
}
module.exports={checkFirstOmission};