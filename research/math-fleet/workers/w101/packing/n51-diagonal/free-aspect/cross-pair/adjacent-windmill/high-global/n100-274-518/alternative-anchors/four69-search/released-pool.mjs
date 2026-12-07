export function examineReleased(side, labels, edges, releases, geometry, options={}) {
  const freeSet=new Set(releases), retained=[],mapping=Array(labels.length).fill(-1);
  for(let i=0;i<labels.length;i++)if(!freeSet.has(i)){mapping[i]=retained.length;retained.push(labels[i]);}
  const filtered=[];
  for(const edge of edges)if(mapping[edge.before]>=0&&mapping[edge.after]>=0)
    filtered.push({before:mapping[edge.before],after:mapping[edge.after],axis:edge.axis});
  const orders=geometry.compileSourceOrders(retained.length,filtered),base=geometry.mandatoryCores(side,retained,orders);
  if(base.status!=="bounds")return{status:"excluded",reason:base.status,nodes:0};
  const counters={nodes:0,core:0,pairs:0,blocked:0,poses:0,leaves:0,capped:0};
  const maxNodes=options.maxNodes??100000,maxRoot=options.maxRoot??2000,maxExamples=options.maxExamples??3;
  const examples=[];
  function inspect(rest,obstacles,bounds,cores,depth){
    if(counters.nodes>=maxNodes){counters.capped++;return false;}
    counters.nodes++;
    if(!rest.length){counters.leaves++;if(examples.length<maxExamples)examples.push(obstacles.slice());return true;}
    const pool=[];
    for(const k of rest){
      const orientations=[[k,k+1],[k+1,k]].map(([w,h])=>({w,h,...geometry.freeLattice(side,w,h,cores)})).filter(v=>v.translations);
      if(!orientations.length){counters.core++;return true;}
      pool.push({k,orientations,count:orientations.reduce((s,c)=>s+c.translations,0)});
    }
    for(let i=0;i<pool.length;i++)for(let j=0;j<i;j++){
      let fits=false;
      for(const a of pool[i].orientations)for(const b of pool[j].orientations){
        const u=a.extremes,v=b.extremes;
        if(u.left[0]+a.w<=v.right[0]||v.left[0]+b.w<=u.right[0]||u.bottom[1]+a.h<=v.top[1]||v.bottom[1]+b.h<=u.top[1])fits=true;
      }
      if(!fits){counters.pairs++;return true;}
    }
    pool.sort((a,b)=>a.count-b.count||b.k-a.k);
    if(depth===0&&options.onlyRoot)return false;
    const choice=pool[0],next=rest.filter(k=>k!==choice.k);
    if(choice.count>maxRoot){counters.capped++;return false;}
    for(const a of choice.orientations)for(const pose of geometry.candidateStarts(side,a.w,a.h,cores)){
      if(counters.nodes>=maxNodes||examples.length>=maxExamples){counters.capped++;return false;}
      counters.poses++;
      const obs=[...obstacles,[choice.k,...pose]],p=geometry.propagateFixedObstacles(side,retained,orders,bounds,obs.map(x=>x.slice(1)));
      if(p.status!=="survives"){counters.blocked++;continue;}
      const done=inspect(next,obs,p.bounds,p.cores,depth+1);
      if(!done)return false;
    }
    return true;
  }
  const complete=inspect(releases.map(i=>labels[i]),[],base.bounds,base.cores,0);
  return{status:examples.length?"relaxation_witness":complete?"excluded":"cap",counters,examples};
}