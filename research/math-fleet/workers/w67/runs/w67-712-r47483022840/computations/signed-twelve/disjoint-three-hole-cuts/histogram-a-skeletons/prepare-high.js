function prepareHighRowsA(roster){
  const size=Array.from({length:4096},(_,mask)=>{let n=0;for(;mask;mask&=mask-1)n++;return n;});
  const d=[3,3,4,4,4,4,5,5,5,5,5,5];
  const pairs=[],triples=[],quads=[];
  for(let x=0;x<6;x++)for(let y=x+1;y<6;y++){
    pairs.push([x,y]);
    for(let z=y+1;z<6;z++){
      triples.push([x,y,z]);
      for(let w=z+1;w<6;w++)quads.push([x,y,z,w]);
    }
  }
  const stateByDegree=new Map();
  for(let code=0;code<729;code++){
    let r=code,out=0,incoming=0;
    for(let i=0;i<6;i++){
      const s=r%3;r=Math.floor(r/3);
      if(s===1)out|=1<<i;
      if(s===2)incoming|=1<<i;
    }
    if(size[out]>5)continue;
    let weight=0;for(let i=0;i<6;i++)if(incoming>>i&1)weight+=d[i]-1;
    for(let isolated=0;isolated<=1;isolated++){
      const target=isolated?14:12;
      const inP=(target-weight)/4,outP=5-size[out];
      if(!Number.isInteger(inP)||inP<0||inP>5||inP+outP>5)continue;
      const key=isolated;
      if(!stateByDegree.has(key))stateByDegree.set(key,[]);
      stateByDegree.get(key).push({out,incoming,inP,outP});
    }
  }
  const instances=[];
  for(const group of roster){
    const [ic,iq,ip]=group.isolates,iso=Array(12).fill(false);
    for(let i=0;i<ic;i++)iso[i]=true;
    for(let i=0;i<iq;i++)iso[2+i]=true;
    for(let i=0;i<ip;i++)iso[6+i]=true;
    for(const entry of group.marked){
      const low=entry.rows,holes=entry.holes;
      const holePair=(u,v)=>holes.some(h=>(h>>u&1)&&(h>>v&1));
      const hSet=new Set(holes);
      const pIn=[],pOut=[];
      for(let u=0;u<6;u++){
        let weight=0;for(let v=0;v<6;v++)if(low[v]>>u&1)weight+=d[v]-1;
        pIn.push(((iso[u]?24:22)-d[u]*(d[u]-1)/2-weight)/4);
        pOut.push(d[u]-size[low[u]]);
      }
      const lowForks=new Set(triples.filter(t=>t.some(u=>t.every(v=>v===u||(low[u]>>v&1)))).map(t=>t.reduce((mask,v)=>mask|1<<v,0)));
      const lowPairRequirement=pairs.map(([u,v])=>{
        let known=(low[u]>>v&1)*(d[u]-1)+(low[v]>>u&1)*(d[v]-1);
        for(let j=0;j<6;j++)if((low[j]>>u&1)&&(low[j]>>v&1))known++;
        const h=holePair(u,v);
        return {u,v,minimum:Math.max(0,(h?2:4)-known),maximum:(h?9:10)-known};
      });
      const domains=[];
      for(let y=6;y<12;y++){
        const choices=[];
        for(const state of stateByDegree.get(Number(iso[y]))){
          const {out,incoming,inP}=state;
          let bad=false;
          const forkWithY=new Set();
          for(const [u,v]of pairs){
            const fork=((out>>u&1)&&(out>>v&1))||((incoming>>u&1)&&(low[u]>>v&1))||((incoming>>v&1)&&(low[v]>>u&1));
            const mask=(1<<u)|(1<<v)|(1<<y);
            if(fork){if(hSet.has(mask)){bad=true;break;}forkWithY.add(mask);}
          }
          if(bad)continue;
          for(const t of triples){
            const mask=t.reduce((m,v)=>m|1<<v,0);
            if(lowForks.has(mask)||hSet.has(mask))continue;
            if(!t.some(u=>forkWithY.has((mask^(1<<u))|(1<<y))||hSet.has((mask^(1<<u))|(1<<y)))){bad=true;break;}
          }
          if(bad)continue;
          for(let u=0;u<6;u++){
            let base=(out>>u&1)*4+(incoming>>u&1)*(d[u]-1);
            for(let j=0;j<6;j++)if((incoming>>j&1)&&(low[j]>>u&1))base++;
            const lowCount=pIn[u]-(out>>u&1),h=holePair(u,y);
            if(base+Math.min(lowCount,inP)<(h?2:4)||base+Math.max(0,lowCount+inP-5)>(h?9:10)){bad=true;break;}
          }
          if(!bad)choices.push(state);
        }
        domains.push(choices);
      }
      if(domains.every(row=>row.length)){
        instances.push({isolates:group.isolates,rows:low,holes,pIn,pOut,lowPairRequirement,domains});
      }
    }
  }
  return {instances,raw_domains:[stateByDegree.get(0).length,stateByDegree.get(1).length]};
}
module.exports=prepareHighRowsA;
