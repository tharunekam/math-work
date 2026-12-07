function finishHighRowsA(instance,options={}){
  const d=[3,3,4,4,4,4,5,5,5,5,5,5],size=Array(4096).fill(0);
  for(let mask=1;mask<4096;mask++)size[mask]=size[mask&(mask-1)]+1;
  const {rows:low,holes,pIn,pOut,lowPairRequirement,domains}=instance;
  const holeSet=new Set(holes),need=[...pIn,...pOut,...lowPairRequirement.map(x=>x.minimum)];
  const maximum=[...pIn,...pOut,...lowPairRequirement.map(x=>x.maximum)];
  const vectors=domains.map(domain=>domain.map(state=>{
    const vec=Array(27).fill(0);
    for(let u=0;u<6;u++){vec[u]=state.out>>u&1;vec[u+6]=state.incoming>>u&1;}
    for(let p=0;p<15;p++){const {u,v}=lowPairRequirement[p];vec[12+p]=(state.out>>u&1)&(state.out>>v&1);}
    return vec;
  }));
  const order=[0,1,2,3,4,5].sort((a,b)=>domains[a].length-domains[b].length||a-b);
  const futureMin=Array.from({length:7},()=>Array(27).fill(0)),futureMax=Array.from({length:7},()=>Array(27).fill(0));
  for(let t=5;t>=0;t--){
    const label=order[t];
    for(let k=0;k<27;k++){
      let mn=1,mx=0;for(const v of vectors[label]){mn=Math.min(mn,v[k]);mx=Math.max(mx,v[k]);}
      futureMin[t][k]=futureMin[t+1][k]+mn;futureMax[t][k]=futureMax[t+1][k]+mx;
    }
  }
  const chosen=Array(6).fill(-1),sum=Array(27).fill(0);
  const stats={nodes:0,complete_cross:0,high_pairs_compatible:0,high_orientations:0,witnesses:0};
  const category=i=>{
    const v=i+6,hole=holes.find(h=>h>>v&1);
    return hole===undefined?-1:hole;
  };
  const previous=order.map((v,t)=>order.slice(0,t).reverse().find(w=>category(w)===category(v)));
  function checkComplete(){
    stats.complete_cross++;
    const states=chosen.map((index,i)=>domains[i][index]);
    const pairs=[],outReq=states.map(s=>s.outP),inReq=states.map(s=>s.inP);
    if(outReq.reduce((a,b)=>a+b,0)!==inReq.reduce((a,b)=>a+b,0))throw Error("high residual arc totals");
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
      const y=i+6,z=j+6,ys=states[i],zs=states[j],available=[];
      for(let direction=0;direction<3;direction++){
        if(direction===1&&(ys.outP===0||zs.inP===0))continue;
        if(direction===2&&(zs.outP===0||ys.inP===0))continue;
        const highForks=new Set();let bad=false;
        for(let u=0;u<6;u++){
          const fork=((ys.incoming>>u&1)&&(zs.incoming>>u&1))||(direction===1&&(ys.out>>u&1))||(direction===2&&(zs.out>>u&1));
          const mask=(1<<u)|(1<<y)|(1<<z);
          if(fork){if(holeSet.has(mask)){bad=true;break;}highForks.add(mask);}
        }
        if(bad)continue;
        for(let u=0;u<6&&!bad;u++)for(let v=u+1;v<6;v++){
          const a=(1<<u)|(1<<v)|(1<<y),b=(1<<u)|(1<<v)|(1<<z);
          if(holeSet.has(a)||holeSet.has(b))continue;
          const forkLow=s=>((s.out>>u&1)&&(s.out>>v&1))||((s.incoming>>u&1)&&(low[u]>>v&1))||((s.incoming>>v&1)&&(low[v]>>u&1));
          if(forkLow(ys)||forkLow(zs))continue;
          const c=(1<<u)|(1<<y)|(1<<z),e=(1<<v)|(1<<y)|(1<<z);
          if(!highForks.has(c)&&!highForks.has(e)&&!holeSet.has(c)&&!holeSet.has(e)){bad=true;break;}
        }
        if(bad)continue;
        const h=holes.some(mask=>(mask>>y&1)&&(mask>>z&1));
        const base=4*Number(direction!==0)+size[ys.incoming&zs.incoming];
        const a=ys.inP-Number(direction===2),b=zs.inP-Number(direction===1);
        if(base+Math.min(a,b)<(h?2:4)||base+Math.max(0,a+b-4)>(h?9:10))continue;
        available.push(direction);
      }
      if(!available.length)return;
      pairs.push({i,j,available});
    }
    stats.high_pairs_compatible++;
    pairs.sort((a,b)=>a.available.length-b.available.length);
    const highRows=Array(6).fill(0);
    function searchHigh(t){
      if(t===pairs.length){
        if(outReq.some(x=>x!==0)||inReq.some(x=>x!==0))return;
        stats.high_orientations++;
        const rows=low.map((row,u)=>states.reduce((mask,state,j)=>mask|((state.incoming>>u&1)<<(j+6)),row));
        for(let i=0;i<6;i++)rows.push(states[i].out|(highRows[i]<<6));
        const ordinary=new Set(),forkCounts=Array(12).fill(0);
        const pairFork=Array.from({length:12},()=>Array(12).fill(0));
        for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++){
          const mask=(1<<a)|(1<<b)|(1<<c),fork=((rows[a]>>b&1)&&(rows[a]>>c&1))||((rows[b]>>a&1)&&(rows[b]>>c&1))||((rows[c]>>a&1)&&(rows[c]>>b&1));
          if(fork){if(holeSet.has(mask))return;for(const i of [a,b,c])forkCounts[i]++;pairFork[a][b]++;pairFork[a][c]++;pairFork[b][c]++;}
          else if(!holeSet.has(mask))ordinary.add(mask);
        }
        if(ordinary.size!==127)throw Error("full ordinary count");
        for(let u=0;u<12;u++){
          if(size[rows[u]]!==d[u])throw Error("full row size");
          if(forkCounts[u]!==22+2*Number(!holes.some(h=>h>>u&1)))throw Error("full fork degree");
          for(let v=u+1;v<12;v++){
            if((rows[u]>>v&1)&&(rows[v]>>u&1))throw Error("opposite arc");
            if(pairFork[u][v]<(holes.some(h=>(h>>u&1)&&(h>>v&1))?2:4))return;
            for(let x=v+1;x<12;x++)for(let w=x+1;w<12;w++)
              if(ordinary.has((1<<u)|(1<<v)|(1<<x))&&ordinary.has((1<<u)|(1<<v)|(1<<w))&&ordinary.has((1<<u)|(1<<x)|(1<<w))&&ordinary.has((1<<v)|(1<<x)|(1<<w)))return;
          }
        }
        stats.witnesses++;witness={rows,holes,ordinary:[...ordinary]};
        return;
      }
      const {i,j,available}=pairs[t];
      for(const dir of available){
        if(dir===0)searchHigh(t+1);
        else{
          const u=dir===1?i:j,v=dir===1?j:i;
          if(outReq[u]===0||inReq[v]===0)continue;
          outReq[u]--;inReq[v]--;highRows[u]|=1<<v;
          searchHigh(t+1);
          highRows[u]^=1<<v;outReq[u]++;inReq[v]++;
        }
        if(witness)return;
      }
    }
    searchHigh(0);
  }
  let witness=null;
  function walk(t){
    stats.nodes++;
    if(t===6){checkComplete();return;}
    const label=order[t],domain=domains[label],prior=previous[t];
    const start=options.no_symmetry||prior===undefined?0:chosen[prior];
    for(let index=start;index<domain.length;index++){
      const vec=vectors[label][index];let valid=true;
      for(let k=0;k<27;k++){
        const value=sum[k]+vec[k];
        if(value+futureMax[t+1][k]<need[k]||value+futureMin[t+1][k]>maximum[k]){valid=false;break;}
      }
      if(!valid)continue;
      for(let k=0;k<27;k++)sum[k]+=vec[k];
      chosen[label]=index;walk(t+1);
      for(let k=0;k<27;k++)sum[k]-=vec[k];
      if(witness)return;
    }
  }
  walk(0);
  return {stats,witness};
}
module.exports=finishHighRowsA;
