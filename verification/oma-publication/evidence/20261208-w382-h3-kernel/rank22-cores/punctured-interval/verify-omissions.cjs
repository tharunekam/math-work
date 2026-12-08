"use strict";

/** Derive every AP and omitted-position statement again from board coordinates. */
function verifyOmissionTree(word,goal,interval,tree,caps) {
  const {a,n,cap}=interval;
  if(!Number.isSafeInteger(word)||word<0||word>=2**45||!Number.isInteger(a)||!Number.isInteger(n)||
      a<0||n<0||n>29||a+n>45||cap!==caps[n]||cap>goal)throw Error("invalid root");
  const left=new Set(Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(word/2**i)%2));
  const forced=p=>{for(let d=1;3*d<=p;d++)
    if(left.has(p-d)&&left.has(p-2*d)&&left.has(p-3*d))return true;
    return false;};
  for(const p of left)if(forced(p))throw Error("left progression");
  const live=new Set();
  for(let p=45;p<90;p++)if((p<45+a||p>=45+a+n)&&!forced(p))live.add(p);
  let nodes=0,edges=0,checks=0,maxDepth=0;
  function residual(row,held,missing) {
    edges++;
    if(!Array.isArray(row)||row.length!==2)throw Error("bad row");
    const [start,step]=row;
    if(!Number.isInteger(start)||!Number.isInteger(step)||start<0||step<1||start+3*step>=90)throw Error("nonphysical AP");
    const current=[];
    for(let j=0;j<4;j++) {
      const p=start+j*step;
      checks++;
      if(p<45){if(!left.has(p))throw Error("required left site unavailable");continue;}
      if(!live.has(p)||missing.has(p))throw Error("inactive right site in an omission row");
      if(!held.has(p))current.push(p);
    }
    return current;
  }
  function check(node,budget,held,missing,depth) {
    if(!Array.isArray(node))throw Error("node absent");
    nodes++;maxDepth=Math.max(maxDepth,depth);
    if(node[0]===0){if(node.length!==1||budget>=0)throw Error("unearned leaf");return;}
    if(node[0]===1){
      if(node.length!==2||node[1].length<=budget)throw Error("few disjoint APs");
      const used=new Set();
      for(const row of node[1]) {
        const candidates=residual(row,held,missing);
        if(!candidates.length)throw Error("empty packed edge");
        for(const p of candidates){if(used.has(p))throw Error("collision in matching");used.add(p);}
      }
      return;
    }
    if(node[0]===3){
      if(node.length!==3||residual([node[1],node[2]],held,missing).length)throw Error("unproved complete AP");
      return;
    }
    if(node[0]!==2||node.length!==4)throw Error("unknown omission rule");
    const candidate=residual([node[1],node[2]],held,missing);
    if(!candidate.length||node[3].length!==candidate.length)throw Error("missing branch");
    const chosen=new Set(held);
    for(let k=0;k<candidate.length;k++){
      const p=candidate[k],deleted=new Set(missing);
      deleted.add(p);
      check(node[3][k],budget-1,chosen,deleted,depth+1);
      chosen.add(p);
    }
  }
  check(tree,live.size-(goal-cap)-1,new Set(),new Set(),0);
  return {nodes,physical_progressions:edges,physical_sites:checks,max_depth:maxDepth,live:live.size};
}
module.exports={verifyOmissionTree};