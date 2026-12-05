// Verify a selected signed vector-plane host using only a single physical
// fragment at a time. The parent status array is a read-only premise.
export function isolatedFragmentObstruction(g, baseD, physical, hosts) {
  const N=g.n,F=physical.length/N,D=new Int16Array(baseD);
  for(const H of hosts)for(const[d,t]of H.cells){if(D[d]>=0&&D[d]!==t)throw Error('inconsistent prescribed sum');D[d]=D[g.opp[d]]=t;}
  const joins=new Map;
  for(let d=1;d<N;d++)if(D[d]>=0){
    const e=g.sub(D[d],d),u=Math.min(d,e),v=Math.max(d,e);
    if(!u||u===v)throw Error('degenerate assumed line');
    joins.set(N*u+v,[u,v]);
  }
  const pairs=[...joins.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const spaces=hosts.map(H=>{
    const pts=[0,...H.space,...H.space.map(x=>g.opp[x])],coset=new Int16Array(N).fill(-1);
    for(let i=0;i<N;i++)if(coset[i]<0)for(const p of pts)coset[g.add(i,p)]=i;
    return {pts,coset};
  });
  for(let f=0;f<F;f++){
    const x=physical.slice(f*N,(f+1)*N),steps=[];let more=true;
    const conflict=(kind,premises)=>({fragment:f,kind,premises,steps});
    while(more){more=false;const positive=[];for(let a=0;a<N;a++)if(x[a]===1)positive.push(a);
      if(positive.length>27)return conflict('28 permanent positives',positive.slice(0,28));
      for(const a of positive)for(const [u,v]of pairs){
        const b=g.add(a,u),c=g.add(a,v),lb=x[b],lc=x[c];
        if(lb&&lc&&lb!==lc)return conflict('different statuses on the two other points of a line',[a,b,c,lb,lc]);
        if(lb&&!lc){x[c]=lb;steps.push(['line',a,b,c,lb]);more=true;}
        if(lc&&!lb){x[b]=lc;steps.push(['line',a,c,b,lc]);more=true;}
      }
      for(let j=0;j<spaces.length;j++){
        const {pts,coset}=spaces[j],buckets=new Map;
        for(const a of positive){const k=coset[a];if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(a);}
        for(const[k,P]of buckets)if(P.length>=3){
          const a=P[0],b=P[1],t=D[g.sub(a,b)];if(t<0)throw Error('unsigned table in an assumed vector host');
          const c=P.find(y=>y!==a&&y!==b&&y!==g.sub(t,g.add(a,b)));if(c===undefined)continue;
          const outsider=positive.find(y=>coset[y]!==k);if(outsider!==undefined)return conflict('equal vector plane with an exterior positive',[j,k,a,b,c,outsider]);
          for(let p=0;p<N;p++){const label=coset[p]===k?1:2;if(x[p]&&x[p]!==label)return conflict('vector plane equality contradicts a physical label',[j,k,a,b,c,p,x[p]]);}
          let changed=false;for(let p=0;p<N;p++)if(!x[p]){x[p]=coset[p]===k?1:2;more=true;changed=true;}
          if(changed)steps.push(['vector',j,k,a,b,c]);
        }
      }
      if(positive.length===27){let changed=false;const present=new Set(positive);
        const overflow=Array.from(x).findIndex((d,i)=>d===1&&!present.has(i));
        if(overflow>=0)return conflict('28 permanent positives',[...positive,overflow]);
        for(let p=0;p<N;p++)if(!x[p]){x[p]=2;changed=true;more=true;}
        if(changed)steps.push(['exactly27',positive]);
      }
    }
  }
  return null;
}
