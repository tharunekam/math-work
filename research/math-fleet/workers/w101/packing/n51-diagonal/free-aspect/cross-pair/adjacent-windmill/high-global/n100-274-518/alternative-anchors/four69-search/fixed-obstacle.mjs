export function candidateStarts(side,width,height,cores) {
  const maxX=side-width,maxY=side-height;
  if(maxX<0||maxY<0)return [];
  const events=new Map(),starts=[];
  const event=(y,id,x0,x1)=>{if(!events.has(y))events.set(y,[]);events.get(y).push([id,x0,x1]);};
  let id=0;
  for(const [,left,right,bottom,top] of cores){
    const x0=Math.max(0,left-width+1),x1=Math.min(maxX,right-1),y0=Math.max(0,bottom-height+1),y1=Math.min(maxY,top-1);
    if(x0>x1||y0>y1)continue;
    event(y0,++id,x0,x1);event(y1+1,-id,x0,x1);
  }
  if(!events.has(0))events.set(0,[]); if(!events.has(maxY+1))events.set(maxY+1,[]);
  const ys=[...events.keys()].sort((a,b)=>a-b),active=new Map();
  for(let k=0;k+1<ys.length;k++){
    for(const [i,x0,x1]of events.get(ys[k])){if(i>0)active.set(i,[x0,x1]);else active.delete(-i);}
    const sorted=[...active.values()].sort((a,b)=>a[0]-b[0]),spans=[];
    let x=0;for(const [a,b]of sorted){if(x<a)spans.push([x,a-1]);x=Math.max(x,b+1);}
    if(x<=maxX)spans.push([x,maxX]);
    for(let y=ys[k];y<ys[k+1];y++)for(const [a,b] of spans)for(let x=a;x<=b;x++)starts.push([x,y,width,height]);
  }return starts;
}

export function propagateFixedObstacles(side,labels,orders,bounds,obstacles) {
  const low=bounds.map(d=>d.low.slice()),high=bounds.map(d=>d.high.slice());
  let rounds=0,forced=0;
  while(true){
    rounds++;let changed=false;
    for(let axis=0;axis<2;axis++){
      const {order,input,output}=orders[axis];
      for(const v of order)for(const u of input[v])if(low[axis][v]<low[axis][u]+labels[u]){
        low[axis][v]=low[axis][u]+labels[u];changed=true;
      }
      for(let i=order.length-1;i>=0;i--){const u=order[i];for(const v of output[u])if(high[axis][u]>high[axis][v]-labels[u]){
        high[axis][u]=high[axis][v]-labels[u];changed=true;
      }}
      if(order.some(v=>low[axis][v]>high[axis][v]))return {status:"bound_contradiction",rounds,forced};
    }
    for(let i=0;i<labels.length;i++)for(const [x,y,w,h]of obstacles){
      const k=labels[i],ok=[low[0][i]+k<=x,high[0][i]>=x+w,low[1][i]+k<=y,high[1][i]>=y+h];
      const count=ok.reduce((a,b)=>a+b,0);
      if(!count)return {status:"obstacle_contradiction",rounds,forced};
      if(count!==1)continue;
      const face=ok.indexOf(true),axis=face>>1;
      if(face%2){const bound=axis?y+h:x+w;if(low[axis][i]<bound){low[axis][i]=bound;changed=true;forced++;}}
      else{const bound=(axis?y:x)-k;if(high[axis][i]>bound){high[axis][i]=bound;changed=true;forced++;}}
    }
    if(!changed)break;
  }
  const cores=[];
  for(let i=0;i<labels.length;i++){const l=high[0][i],r=low[0][i]+labels[i],b=high[1][i],t=low[1][i]+labels[i];if(l<r&&b<t)cores.push([i,l,r,b,t]);}
  for(const [x,y,w,h]of obstacles)cores.push([-1,x,x+w,y,y+h]);
  return{status:"survives",bounds:low.map((v,d)=>({low:v,high:high[d]})),cores,rounds,forced};
}

export function searchTwoPinned(side, labels,orders,bounds,cores,k1,k2,options={}) {
  function starts(k,c){return candidateStarts(side,k,k+1,c).concat(candidateStarts(side,k+1,k,c));}
  const one=starts(k1,cores),two=starts(k2,cores);
  const [first,mate,placements]=one.length<=two.length?[k1,k2,one]:[k2,k1,two];
  const counts={firstTotal:placements.length,firstProcessed:0,firstContradictions:0,firstNoMate:0,mateCandidates:0,bothContradictions:0,bothSurvive:0},examples=[];
  for(const pose of placements){
    const p=propagateFixedObstacles(side,labels,orders,bounds,[pose]);counts.firstProcessed++;
    if(p.status!=="survives"){counts.firstContradictions++;continue;}
    const mates=starts(mate,p.cores);counts.mateCandidates+=mates.length;
    if(!mates.length){counts.firstNoMate++;continue;}
    for(const other of mates){
      const q=propagateFixedObstacles(side,labels,orders,p.bounds,[pose,other]);
      if(q.status!=="survives")counts.bothContradictions++;
      else{counts.bothSurvive++;if(examples.length<(options.maxExamples??8))examples.push({first:[first,...pose],second:[mate,...other],cores:q.cores.length});}
    }
  }
  return{first,mate,status:counts.bothSurvive?"survives":"excluded",counts,examples};
}