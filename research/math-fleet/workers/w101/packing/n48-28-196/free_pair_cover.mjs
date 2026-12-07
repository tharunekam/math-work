import {largeWindow} from "./large_axis_windows.mjs";

function pairIndex(a,b,n) {
  return a*(2*n-a-1)/2 + b-a-1;
}

// Every unordered pair belongs to at least one explicit query. An exhausted
// larger free set covers all its pairs by monotonicity of the admissible starts.
export function freePairCover(side,tiles,radius,axis,{seed=1,groupSize=6,budget=100000}={}) {
  const n=tiles.length, labels=tiles.map(t=>t[0]).sort((a,b)=>a-b), pairs=n*(n-1)/2;
  const proved=new Uint8Array(pairs), tests=[];
  let state=seed>>>0, remaining=pairs, witness=null;
  const random=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0)/4294967296);
  const indexes=group=>group.flatMap((a,i)=>group.slice(i+1).map(b=>pairIndex(a,b,n)));
  function check(group,cap) {
    const allowed=group.map(i=>labels[i]);
    const result=largeWindow(side,tiles,radius,{axis,budget:cap,freeLabels:allowed});
    const ids=indexes(group);
    let added=0;
    if(result.status==="excluded") for(const id of ids) if(!proved[id]) {
      proved[id]=1; remaining--; added++;
    }
    if(result.witness)witness=result.witness;
    tests.push({free:allowed,status:result.status,added,nodes:result.fillNodes??result.nodes,
                schedules:result.schedules??0,budget:cap});
    return added;
  }
  let misses=0;
  for(let turn=0;turn<2*pairs && remaining && !witness && misses<14;turn++) {
    let chosen=[],score=-1;
    for(let trial=0;trial<85;trial++) {
      const group=new Set();
      while(group.size<Math.min(n,groupSize)) group.add(Math.floor(random()*n));
      const row=[...group].sort((a,b)=>a-b);
      const gain=indexes(row).reduce((s,k)=>s+1-proved[k],0);
      if(gain>score){score=gain;chosen=row;}
      if(gain===groupSize*(groupSize-1)/2)break;
    }
    if(score<=1)break;
    const added=check(chosen,budget);
    misses=added?0:misses+1;
  }
  const unresolved=[];
  for(let a=0;a<n&&!witness;a++) for(let b=a+1;b<n&&!witness;b++) {
    const id=pairIndex(a,b,n);
    if(!proved[id]) {
      check([a,b],budget*4);
      if(!proved[id])unresolved.push([labels[a],labels[b]]);
    }
  }
  const reread=new Uint8Array(pairs);
  for(const row of tests.filter(t=>t.status==="excluded")) {
    for(const u of indexes(row.free.map(k=>labels.indexOf(k))))reread[u]=1;
  }
  const verified=reread.reduce((a,b)=>a+b,0);
  if(verified!==pairs-remaining)throw Error("Cover receipt disagrees with replay");
  return {side,radius,axis,pairs,excluded:verified,unresolved,tests,witness};
}
