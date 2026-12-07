export function assignExactOrder(labels, pair, options={}) {
  const n=labels.length, side=options.side??376, radius=options.radius??4, maxNodes=options.nodes??5000;
  if(labels.reduce((sum,k)=>sum+k*(k+1),0)!==side*side)throw Error('exact square area required');
  const p=pair.p, q=pair.q, rank=new Int16Array(n);
  for(let j=0;j<n;j++)rank[q[j]]=j;
  const before=[[],[]],after=[[],[]];
  for(let d=0;d<2;d++){before[d]=Array.from({length:n},()=>[]);after[d]=Array.from({length:n},()=>[]);}
  for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
    const i=p[u],j=p[v],d=rank[i]<rank[j]?0:1;before[d][j].push(i);after[d][i].push(j);
  }
  const dx=[],dy=[];
  for(const k of labels){dx.push(k,k+1);dy.push(k+1,k);}
  const initial=labels.map(k=>dx.map((_,c)=>c).filter(c=>Math.abs(labels[c>>1]-k)<=radius));
  let visits=0, cutoff=false, answer=null, hallRejects=0, geometricRejects=0, uncovered=0, forcedCells=0;
  function hasMatching(dom){
    const match=new Int16Array(n).fill(-1);
    function augment(i,seen){
      for(const c of dom[i]){
        const j=c>>1;if(seen[j])continue;seen[j]=1;
        if(match[j]<0||augment(match[j],seen)){match[j]=i;return true;}
      }return false;
    }
    for(const i of [...p].sort((i,j)=>dom[i].length-dom[j].length))if(!augment(i,new Uint8Array(n)))return false;
    return true;
  }
  function visit(dom) {
    if(visits>=maxNodes){cutoff=true;return false;}visits++;
    let changed=true,lastX,lastY,maxW,maxH;
    const minStart=[new Int16Array(n),new Int16Array(n)], maxEnd=[new Int16Array(n).fill(side),new Int16Array(n).fill(side)];
    const forceLeft=[new Int16Array(n).fill(side), new Int16Array(n).fill(side)],forceRight=[new Int16Array(n), new Int16Array(n)];
    while(changed){
      changed=false;
      const reserved=new Int16Array(n).fill(-1);
      for(let i=0;i<n;i++){
        if(!dom[i].length)return false;
        let k=dom[i][0]>>1;if(dom[i].every(c=>(c>>1)===k)){if(reserved[k]>=0)return false;reserved[k]=i;}
      }
      for(let i=0;i<n;i++){const a=dom[i],b=a.filter(c=>reserved[c>>1]<0||reserved[c>>1]===i);if(!b.length)return false;if(b.length<a.length){dom[i]=b;changed=true}}
      const dim=[dx,dy],slack=[];
      for(let d=0;d<2;d++){
        const lo=dom.map(a=>a.reduce((v,c)=>Math.min(v,dim[d][c]),Infinity)),lower=new Int16Array(n),upper=new Int16Array(n),limit=new Int16Array(n);
        for(const i of p){let bound=minStart[d][i];for(const j of before[d][i])bound=Math.max(bound,lower[j]+lo[j]);lower[i]=bound;}
        for(let t=n-1;t>=0;t--){let i=p[t],bound=side-maxEnd[d][i];for(const j of after[d][i])bound=Math.max(bound,upper[j]+lo[j]);upper[i]=bound;limit[i]=side-lower[i]-bound;}
        if(d===0){lastX=lower;maxW=limit;}else{lastY=lower;maxH=limit;}
        slack.push(limit);
      }
      for(let i=0;i<n;i++){const a=dom[i],b=a.filter(c=>dx[c]<=slack[0][i]&&dy[c]<=slack[1][i]);if(!b.length){geometricRejects++;return false;}if(b.length<a.length){dom[i]=b;changed=true;}}
      if(changed)continue;
      const low=[lastX,lastY],lim=[maxW,maxH];
      const ends=[[],[]], coords=[[],[]];
      for(let d=0;d<2;d++){
        const points=new Set([0,side]);for(let i=0;i<n;i++){ends[d][i]=low[d][i]+lim[d][i];points.add(low[d][i]);points.add(ends[d][i]);}
        coords[d]=Array.from(points).sort((u,v)=>u-v);
      }
      const yc=coords[1],ymap=new Map(yc.map((v,t)=>[v,t])),yb=[],ye=[];
      for(let i=0;i<n;i++){yb[i]=ymap.get(low[1][i]);ye[i]=ymap.get(ends[1][i]);}
      const cnt=new Int16Array(yc.length),ids=new Int16Array(yc.length);
      for(let xi=1;xi<coords[0].length;xi++){
        const x0=coords[0][xi-1],x1=coords[0][xi];cnt.fill(0);ids.fill(0);
        for(let i=0;i<n;i++)if(low[0][i]<=x0&&x1<=ends[0][i]){
          cnt[yb[i]]++;cnt[ye[i]]--;ids[yb[i]]^=i;ids[ye[i]]^=i;
        }
        let count=0,owner=0;
        for(let t=0;t+1<yc.length;t++){count+=cnt[t];owner^=ids[t];if(count===0){uncovered++;return false;}
          if(count===1){
            const j=owner;forcedCells++;forceLeft[0][j]=Math.min(forceLeft[0][j],x0);forceRight[0][j]=Math.max(forceRight[0][j],x1);
            forceLeft[1][j]=Math.min(forceLeft[1][j],yc[t]);forceRight[1][j]=Math.max(forceRight[1][j],yc[t+1]);
          }
        }
      }
      for(let i=0;i<n;i++){
        const a=dom[i],b=a.filter(c=>dx[c]>=forceRight[0][i]-forceLeft[0][i]&&dy[c]>=forceRight[1][i]-forceLeft[1][i]);
        if(!b.length){geometricRejects++;return false;}if(b.length<a.length){dom[i]=b;changed=true;}
        for(let d=0;d<2;d++)if(forceLeft[d][i]<forceRight[d][i]){
          const maximum=b.reduce((v,c)=>Math.max(v,dim[d][c]),0),l=forceRight[d][i]-maximum,u=forceLeft[d][i]+maximum;
          if(l>minStart[d][i]){minStart[d][i]=l;changed=true;}
          if(u<maxEnd[d][i]){maxEnd[d][i]=u;changed=true;}
        }
      }
    }
    if(!hasMatching(dom)){hallRejects++;return false;}
    let selected=-1,priority=Infinity;
    for(let i=0;i<n;i++)if(dom[i].length>1){
      const count=dom[i].length,distance=Math.min(maxW[i],maxH[i])-Math.min(...dom[i].map(c=>labels[c>>1]));
      const rank=count+0.004*distance-0.0003*labels[i];
      if(rank<priority){priority=rank;selected=i;}
    }
    if(selected<0){
      answer=dom.map((a,i)=>{const c=a[0];return [labels[c>>1],lastX[i],lastY[i],dx[c],dy[c]]});return true;
    }
    const a=dom[selected].slice().sort((u,v)=>Math.abs(labels[u>>1]-labels[selected])-Math.abs(labels[v>>1]-labels[selected]) || Math.abs((u&1)-pair.rotation[selected])-Math.abs((v&1)-pair.rotation[selected]));
    for(const c of a){let next=dom.slice();next[selected]=[c];if(visit(next))return true;if(cutoff)break;}return false;
  }
  visit(initial);return{visits,cutoff,answer,hallRejects,geometricRejects,uncovered,forcedCells,radius,side};
}
