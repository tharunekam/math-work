"use strict";

/** Physical progressions whose left sites are all present become hyperedges
 * on the right. A selection must omit at least one vertex of each hyperedge.
 * Disjoint edges give a lower bound on omissions. If that bound is too weak,
 * each possible omission in a chosen edge gives one smaller problem.
 */
function makeOmissionSearch() {
  const aps=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
    const points=[a,a+d,a+2*d,a+3*d];
    if(points[3]<45)continue;
    let ll=0,lh=0,rl=0,rh=0;const right=[];
    for(const p of points){
      if(p<32)ll|=1<<p;
      else if(p<45)lh|=1<<(p-32);
      else {right.push(p-45);if(p<77)rl|=1<<(p-45);else rh|=1<<(p-77);}
    }
    aps.push({a,d,ll,lh,rl,rh,right});
  }
  function geometry(word) {
    const lo=word|0,hi=Math.floor(word/2**32),active=aps.filter(e=>(lo&e.ll)===e.ll&&(hi&e.lh)===e.lh);
    let bannedLo=0,bannedHi=0;
    for(const e of active)if(e.right.length===1){bannedLo|=e.rl;bannedHi|=e.rh;}
    const edges=active.filter(e=>e.right.length>1&&!(e.rl&bannedLo)&&!(e.rh&bannedHi)).sort((x,y)=>x.right.length-y.right.length);
    const minimal=[];
    for(const e of edges)if(!minimal.some(k=>(e.rl&k.rl)===k.rl&&(e.rh&k.rh)===k.rh))minimal.push(e);
    const live=[];
    for(let i=0;i<45;i++)if(i<32?!(bannedLo&(1<<i)):!(bannedHi&(1<<(i-32))))live.push(i);
    return {live,minimal};
  }
  function check(board,window,cap,limit) {
    const [a,n]=window;
    const vertices=board.live.filter(i=>i<a||i>=a+n);
    let lo=0,hi=0;
    for(const i of vertices){if(i<32)lo|=1<<i;else hi|=1<<(i-32);}
    const edges=board.minimal.filter(e=>(lo&e.rl)===e.rl&&(hi&e.rh)===e.rh);
    const bound=limit-cap;
    let states=0,packed=0,branches=0,maxDepth=0;
    function visit(current,remaining,depth) {
      states++;maxDepth=Math.max(maxDepth,depth);
      if(remaining<0)return [0];
      if(current.length===0)return null;
      const degree=new Uint16Array(45);
      for(const e of current)for(const j of e.right)degree[j]++;
      // Short edges usually give the best matching. Within each length, try
      // the least contested sites first to preserve other disjoint choices.
      const weight=e=>e.right.reduce((s,j)=>s+degree[j],0);
      const priority=current.map(e=>[e,weight(e)]).sort((x,y)=>
        x[0].right.length-y[0].right.length||x[1]-y[1]);
      let takenLo=0,takenHi=0;
      const matching=[];
      for(const [e] of priority){
        if((takenLo&e.rl)||(takenHi&e.rh))continue;
        matching.push([e.a,e.d]);takenLo|=e.rl;takenHi|=e.rh;
        if(matching.length>remaining){packed++;return [1,matching];}
      }
      if(remaining===0)throw Error("unreachable empty matching on nonempty edge list");
      const shortest=priority[0][0].right.length;
      let pivot=priority[0];
      for(const x of priority){if(x[0].right.length!==shortest)break;if(x[1]>pivot[1])pivot=x;}
      const children=[];
      for(const j of pivot[0].right){
        const mask=1<<(j%32),rest=current.filter(e=>j<32?!(e.rl&mask):!(e.rh&mask));
        const child=visit(rest,remaining-1,depth+1);
        if(child===null)return null;
        children.push(child);
      }
      branches++;
      return [2,pivot[0].a,pivot[0].d,children];
    }
    const tree=visit(edges,vertices.length-bound-1,0);
    return {tree,states,packed,branches,maxDepth,live:vertices.length,edges:edges.length};
  }
  return {geometry,check};
}
module.exports={makeOmissionSearch};