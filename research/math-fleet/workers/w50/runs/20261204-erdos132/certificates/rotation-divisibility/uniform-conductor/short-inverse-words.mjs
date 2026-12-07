function algebra(trace) {
  const add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
  const norm=x=>x[0]*x[0]+trace*x[0]*x[1]+x[1]*x[1];
  const mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]+trace*x[1]*y[1]];
  const cn=x=>[x[0]+trace*x[1],-x[1]];
  return {add,sub,norm,mul,cn};
}

function forestAudit(points,trace,verbose=false) {
  const K=algebra(trace), n=points.length, edges=[], labels=new Map();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const v=K.sub(points[j],points[i]),d=K.norm(v);
    if(!d) throw Error('coincident sites');
    const e={i,j,v,d};
    edges.push(e);
    if(!labels.has(d))labels.set(d,[]);
    labels.get(d).push(e);
  }
  const diameter=Math.max(...labels.keys()), out=[];
  for(const [seed,initial] of labels){
    const parent=Array.from({length:n},(_,i)=>i),adj=Array.from({length:n},()=>[]);
    const find=i=>parent[i]===i?i:(parent[i]=find(parent[i]));
    function join(e,cost,depth) {
      const a=find(e.i),b=find(e.j);
      if(a===b)return false;
      parent[a]=b;
      adj[e.i].push([e.j,cost,depth]);
      adj[e.j].push([e.i,cost,depth]);
      return true;
    }
    function path(i,j) {
      const st=[[i,-1,0,0]];
      while(st.length){
        const [u,b,c,h]=st.pop();
        if(u===j)return [c,h];
        for(const [v,sz,dep] of adj[u])if(v!==b)st.push([v,u,c+sz,Math.max(h,dep)]);
      }
      throw Error('missing forest path');
    }
    let total=0;
    for(const e of initial)if(join(e,1,1))total++;
    const seedRank=total,stages=[];
    for(;;){
      let high;
      for(const e of edges)if(find(e.i)===find(e.j)&&(!high||high.d<e.d))high=e;
      if(!high)throw Error('empty forest');
      const [cost,depth]=path(high.i,high.j);
      if(cost>total||high.d>seed*cost*cost)throw Error('word or geometric bound violated');
      if(high.d===diameter){
        const D=labels.size,g=Math.max(1,D-1),q=Math.floor((n-2)/g),r=(n-2)%g;
        const B=(1+q)**(g-r)*(2+q)**r;
        if(seed!==diameter&&(cost>B||depth+1>D))throw Error('balanced bound failed');
        out.push({seed,seedRank,outcome:'diameter',stages:stages.length,cost,depth:seed===diameter?1:depth+1,cap:B});
        break;
      }
      const candidates=labels.get(high.d);
      const before=total, template=high.v;
      let count=0;
      for(const e of candidates){
        if(join(e,cost,depth+1)){
          count++;
          // (e/template)*template=e, certified in the quadratic integer basis.
          const numerator=K.mul(e.v,K.cn(template)),lhs=K.mul(numerator,template);
          if(lhs.some((x,i)=>x!==e.v[i]*high.d)||K.norm(numerator)!==high.d**2)throw Error('rotation');
        }
      }
      if(count===0){
        if(candidates.length>n)throw Error('purported rare distance is abundant');
        out.push({seed,seedRank,outcome:'second rare',stages:stages.length,rare:high.d,multiplicity:candidates.length});
        break;
      }
      stages.push({d:high.d,adds:count});
      total+=count*cost;
      if(total>(1+count)*before)throw Error('incorrect simultaneous cost');
    }
  }
  return out;
}

function fullForestAudit() {
  const totals={configurations:0,seeds:0,diameters:0,secondRare:0,nontrivial:0,maxStages:0,maxTerms:0,oneRare:0,oneRareSeeds:0};
  const examples=[];
  for(const trace of [0,1]){
    const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
    for(let mask=0;mask<2**grid.length;mask++){
      const P=grid.filter((_,i)=>(mask & (1<<i))!==0);
      if(P.length<4)continue;
      const result=forestAudit(P,trace);
      totals.configurations++;
      const anySecond=result.some(x=>x.outcome==='second rare');
      const counts=new Map(),K=algebra(trace);
      for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
        const x=K.norm(K.sub(P[i],P[j]));
        counts.set(x,(counts.get(x)||0)+1);
      }
      const R=[...counts.values()].filter(k=>k<=P.length).length;
      if(R===1){
        totals.oneRare++;totals.oneRareSeeds+=result.length;
        if(anySecond)throw Error('second rare in an actual one-rare case');
      }
      for(const w of result){
        totals.seeds++;totals.maxStages=Math.max(totals.maxStages,w.stages);
        if(w.stages>0)totals.nontrivial++;
        if(w.outcome==='diameter'){totals.diameters++;totals.maxTerms=Math.max(totals.maxTerms,w.cost);}
        else totals.secondRare++;
        if(w.stages>1&&examples.length<3)examples.push({trace,P,w});
      }
    }
  }
  return {totals,examples};
}

console.log(JSON.stringify(fullForestAudit(), null, 2));
