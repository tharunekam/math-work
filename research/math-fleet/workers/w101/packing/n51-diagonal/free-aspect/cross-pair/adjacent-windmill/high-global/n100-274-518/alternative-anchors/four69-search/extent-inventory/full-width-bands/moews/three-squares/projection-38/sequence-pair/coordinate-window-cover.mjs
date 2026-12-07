export function searchCoverWindow(seed, side, radius, options={}) {
 const n=seed.length, w=seed.map(t=>t[3]),h=seed.map(t=>t[4]),pairs=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs.push([i,j]);
 const initial=new Int16Array(5*n);
 for(let i=0;i<n;i++){
  initial[4*n+i]=3;
  initial[i]=Math.max(0,seed[i][1]-radius);initial[n+i]=Math.min(side-seed[i][0],seed[i][1]+radius);
  initial[2*n+i]=Math.max(0,seed[i][2]-radius);initial[3*n+i]=Math.min(side-seed[i][0],seed[i][2]+radius);
 }
 const limits=options.maxNodes??40000;
 let nodes=0, propagations=0, capacityPrunes=0,solution=null,unknown=false;
 function candidate(s,i,j){
  return (s[i]+w[i]<=s[n+j]?1:0)|(s[j]+w[j]<=s[n+i]?2:0)|
   (s[2*n+i]+h[i]<=s[3*n+j]?4:0)|(s[2*n+j]+h[j]<=s[3*n+i]?8:0);
 }
 function edge(s,i,j,dir){
  let off=0,sz=w;
  if(dir>=4){off=2*n;sz=h;}
  if(dir===2||dir===8)[i,j]=[j,i];
  let changed=false;
  if(s[4*n+i]===3 && s[off+i]+sz[i]+1>s[off+n+j]){
   s[4*n+i]=dir>=4?2:1;changed=true;
  }
  const low=s[off+i]+sz[i], high=s[off+n+j]-sz[i];
  if(s[off+j]<low){s[off+j]=low;changed=true;}
  if(s[off+n+i]>high){s[off+n+i]=high;changed=true;}
  return changed;
 }
 function capacity(s){
  const counts=new Int32Array(side+1);
  for(const d of [0,1]){
    counts.fill(0);const off=2*n*d,sz=d?h:w,other=d?w:h;
    for(let i=0;i<n;i++){
      const l=s[off+n+i],r=s[off+i]+sz[i];
      if(l<r){counts[l]+=other[i];counts[r]-=other[i];}
    }
    let occupancy=0;for(let j=0;j<side;j++)if((occupancy+=counts[j])>side)return false;
  }
  return true;
 }
 function cover(s) {
  const xc=[0,side],yc=[0,side],rects=[],gap=side*side-seed.reduce((a,t)=>a+t[0]*(t[0]+1),0);
  if(gap<0)return -1;
  for(let i=0;i<n;i++){
   const bits=s[4*n+i],k=seed[i][0],W=k+Number(!!(bits&2)),H=k+Number(!!(bits&1));
   const box=[s[i],Math.min(side,s[n+i]+W),s[2*n+i],Math.min(side,s[3*n+i]+H)];
   rects.push(box);xc.push(box[0],box[1]);yc.push(box[2],box[3]);
  }
  const xs=[...new Set(xc)].sort((a,b)=>a-b),ys=[...new Set(yc)].sort((a,b)=>a-b),stride=xs.length;
  const ranksX=new Map(xs.map((x,i)=>[x,i])),ranksY=new Map(ys.map((y,i)=>[y,i]));
  const count=new Int16Array(stride*ys.length),tag=new Int16Array(count.length);
  const req=Array.from({length:n},()=>[side,0,side,0]),area=new Int32Array(n);let empty=0,changed=false;
  for(let i=0;i<n;i++){
   const [L,R,B,T]=rects[i],a=ranksX.get(L),b=ranksX.get(R),c=ranksY.get(B)*stride,d=ranksY.get(T)*stride;
   for(const [q,sgn]of [[a+c,1],[b+c,-1],[a+d,-1],[b+d,1]]){count[q]+=sgn;tag[q]^=i+1;}
  }
  for(let j=0;j+1<ys.length;j++)for(let k=0;k+1<xs.length;k++){
   const q=j*stride+k;if(k){count[q]+=count[q-1];tag[q]^=tag[q-1];}
   if(j){count[q]+=count[q-stride];tag[q]^=tag[q-stride];}
   if(j&&k){count[q]-=count[q-stride-1];tag[q]^=tag[q-stride-1];}
   const size=(xs[k+1]-xs[k])*(ys[j+1]-ys[j]);
   if(!count[q]){empty+=size;if(empty>gap)return -1;}
   if(count[q]===1){
    const i=tag[q]-1,a=req[i];area[i]+=size;
    a[0]=Math.min(a[0],xs[k]);a[1]=Math.max(a[1],xs[k+1]);
    a[2]=Math.min(a[2],ys[j]);a[3]=Math.max(a[3],ys[j+1]);
   }
  }
  for(let i=0;i<n;i++)if(area[i]){
   const k=seed[i][0],a=req[i];if(area[i]>k*(k+1)+gap-empty)return -1;
   if(empty!==gap)continue;
   let dom=s[4*n+i];
   for(let bit=0;bit<=1;bit++)if(dom&(1<<bit)){
    const width=k+bit,height=k+1-bit;
    if(Math.max(s[i],a[1]-width)>Math.min(s[n+i],a[0])||
      Math.max(s[2*n+i],a[3]-height)>Math.min(s[3*n+i],a[2]))dom&=~(1<<bit);
   }
   if(!dom)return -1;
   if(s[4*n+i]!==dom){s[4*n+i]=dom;changed=true;}
   const limits=[Math.max(s[i],a[1]-k-Number(!!(dom&2))),Math.min(s[n+i],a[0]),
    Math.max(s[2*n+i],a[3]-k-Number(!!(dom&1))),Math.min(s[3*n+i],a[2])];
   for(let j=0;j<4;j++)if(s[j*n+i]!==limits[j]){s[j*n+i]=limits[j];changed=true;}
  }
  return Number(changed);
 }
 function dfs(s,guard){
  if(solution)return;
  if(++nodes>limits){unknown=true;return;}
  let changed=true;
  while(changed){
    changed=false;propagations++;
    for(let i=0;i<n;i++){
      const k=seed[i][0],bits=s[4*n+i];let dom=bits;
      if(s[i]+k>side||s[2*n+i]+k+1>side)dom&=2;
      if(s[i]+k+1>side||s[2*n+i]+k>side)dom&=1;
      if(!dom)return;
      if(bits!==dom){s[4*n+i]=dom;changed=true;}
      w[i]=k+Number(dom===2);h[i]=k+Number(dom===1);
      if(s[n+i]>side-w[i]){s[n+i]=side-w[i];changed=true;}
      if(s[3*n+i]>side-h[i]){s[3*n+i]=side-h[i];changed=true;}
    }
    for(let i=0;i<n;i++)if(s[i]>s[n+i]||s[2*n+i]>s[3*n+i])return;
    for(let t=0;t<pairs.length;t++){
      const [i,j]=pairs[t], bits=candidate(s,i,j)&(guard[t]||15);
      if(!bits)return;
      if((bits&(bits-1))===0){if(edge(s,i,j,bits))changed=true;}
    }
    if(!changed){const result=cover(s);if(result<0)return;changed=result>0;}
  }
  if(!capacity(s)){capacityPrunes++;return;}
  let target=-1,minCount=5,weight=-1,opts=0;
  for(let t=0;t<pairs.length;t++){
    const [i,j]=pairs[t];
    const dx=Math.min(s[i]+w[i],s[j]+w[j])-Math.max(s[i],s[j]);
    const dy=Math.min(s[2*n+i]+h[i],s[2*n+j]+h[j])-Math.max(s[2*n+i],s[2*n+j]);
    if(dx<=0||dy<=0)continue;
    const bits=candidate(s,i,j)&(guard[t]||15), count=(bits&1)+((bits>>1)&1)+((bits>>2)&1)+((bits>>3)&1);
    const g=dx*dy;
    if(count<minCount||count===minCount&&g>weight){target=t;minCount=count;weight=g;opts=bits;}
  }
  if(target===-1){
    const full=seed.map(([k,,,wi],i)=>{
     const bit=s[4*n+i]===3?Number(k<wi):Number(s[4*n+i]===2);
     return [k,s[i],s[2*n+i],k+bit,k+1-bit];
   });
   let split=-1;
   for(const [i,j] of pairs){
     const a=full[i],b=full[j];
     if(a[1]+a[3]<=b[1]||b[1]+b[3]<=a[1]||a[2]+a[4]<=b[2]||b[2]+b[4]<=a[2])continue;
     split=s[4*n+i]===3?i:j;
     if(s[4*n+split]!==3)throw Error("fixed overlaps after propagation");
     break;
   }
   if(split<0){solution=full;return;}
   const pref=seed[split][3]===seed[split][0]?1:2;
   for(const value of [pref,3-pref]){
     const next=s.slice();next[4*n+split]=value;dfs(next,guard);
     if(solution||nodes>=limits){if(!solution)unknown=true;return;}
   }
   return;
  }
  const [i,j]=pairs[target],cost=[seed[i][1]+w[i]-seed[j][1],seed[j][1]+w[j]-seed[i][1],
    seed[i][2]+h[i]-seed[j][2],seed[j][2]+h[j]-seed[i][2]];
  const available=[0,1,2,3].filter(d=>opts&(1<<d)).sort((a,b)=>cost[a]-cost[b]||a-b);
  for(const d of available){
    const nextGuard=guard.slice();nextGuard[target]=1<<d;
    dfs(s.slice(),nextGuard);
    if(solution||nodes>=limits){if(!solution)unknown=true;return;}
  }
 }
 dfs(initial,new Uint8Array(pairs.length));
 return {status:solution?"feasible":unknown?"unknown":"infeasible",solution,nodes,propagations,capacityPrunes};
}