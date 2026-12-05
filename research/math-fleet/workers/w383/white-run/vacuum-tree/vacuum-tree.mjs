function children(y) {
  const m=y.length;
  function step(s,i){return ((y[i]^((s>>1)|(s&1)))<<1)|(s>>1)}
  const b=[0,1,2,3];
  for(let i=m-1;i>=0;i--) for(let a=0;a<4;a++) b[a]=step(b[a],i);
  const seen=new Set(),ws=[];
  for(let a=0;a<4;a++){
    const orbit=[], map=[-1,-1,-1,-1]; let s=a;
    while(map[s]<0){map[s]=orbit.length;orbit.push(s);s=b[s];}
    const cyc=orbit.slice(map[s]);const tag=Math.min(...cyc);
    if(seen.has(tag))continue;seen.add(tag);
    const n=m*cyc.length,x=new Uint8Array(n);let c=tag;
    for(let j=n-1;j>=0;j--){x[j]=c>>1;c=step(c,j%m)}
    if(c!==tag)throw Error("cyclic state");
    for(let j=0;j<n;j++)if((x[(j+n-1)%n]^(x[j]|x[(j+1)%n]))!==y[j%m])throw Error("forward mismatch");
    ws.push(x);
  }return ws;
}
function stats(w){let max0=0,max1=0,k=0,last=-1;for(let j=0;j<2*w.length;j++){let b=w[j%w.length];if(b===last)k++;else{k=1;last=b}if(b)max1=Math.max(max1,k);else max0=Math.max(max0,k)}return [Math.min(max0,w.length),Math.min(max1,w.length)]}
function retreatCost(w) {
  const m=w.length, N=4*m;
  const known=new Int32Array(N);known.fill(-1);
  const inpath=new Int32Array(N);inpath.fill(-1);
  const path=new Int32Array(N);
  for(let v=0;v<N;v++){
    if(known[v]>=0)continue;
    let q=v,k=0;
    while(known[q]<0&&inpath[q]<0){inpath[q]=k;path[k++]=q;const i=q>>2,s=q&3;
      q=4*((i+m-1)%m)+(((w[i]^((s>>1)|(s&1)))<<1)|(s>>1));}
    if(known[q]<0)for(let j=inpath[q];j<k;j++)known[path[j]]=0;
    let d=known[q];
    while(k){let e=path[--k];if(known[e]<0)known[e]=++d;else d=known[e];inpath[e]=-1;}
  }
  let max=0;for(const c of known)max=Math.max(max,c);return max;
}
function ringBasin(m,threshold){
 const N=2**m,mask=N-1;
 function forward(x){const l=((x<<1)&mask)|(x>>(m-1)),r=(x>>1)|((x&1)<<(m-1));return l^(x|r);}
 const time=new Int32Array(N);time[0]=1;const path=[];let max=0,card=1;
 for(let a=1;a<N;a++){if(time[a])continue;
   let q=a;path.length=0;while(!time[q]){time[q]=-2;path.push(q);q=forward(q);}
   let b=time[q];
   if(b<0)for(const v of path)time[v]=-1;
   else while(path.length){const v=path.pop();time[v]=++b;max=Math.max(max,b-1);if(b-1<=threshold)card++;}
 }
 return {m,configurations:N,cap:threshold,qualifying:card,maxFiniteDepth:max};
}
function explore(depth) {
  const ringWidths=[3,6,12,18,21,24], projected=ringWidths.map(()=>1);
  const root=Uint8Array.of(0), init=retreatCost(root), lengths=new Set([1]);
  let rows=[{word:Uint8Array.of(1),cost:init}],gap=0,excess=0,
     period=1,longestDelay=0,totalConfigs=1,totalNecklaces=1,checkpoints=[];
  for(let t=1;t<=depth;t++){
    const next=[];
    for(const {word,cost} of rows){
      const m=word.length;lengths.add(m);period=Math.max(period,m);
      totalConfigs+=m;totalNecklaces++;
      for(let i=0;i<ringWidths.length;i++)if(ringWidths[i]%m===0)projected[i]+=m;
      gap=Math.max(gap,stats(word)[0]);excess=Math.max(excess,cost-init*t);
      const wait=retreatCost(word);longestDelay=Math.max(longestDelay,wait);
      if(t<depth)for(let child of children(word))next.push({word:child,cost:cost+wait});
    }
    if(t<11||t%1000===0||t===depth)checkpoints.push({t,strictNecklaces:rows.length,globalConfigurations:totalConfigs,globalNecklaces:totalNecklaces,gap,period,localRetreat:longestDelay,allPathRetreat:excess+init*t});
    rows=next;
  }
  const forward=ringWidths.map(m=>ringBasin(m,depth));
  if(forward.some((v,i)=>v.qualifying!==projected[i]))throw Error("independent cyclic-ring enumeration disagrees");
  return {depth,primitivePeriods:[...lengths].sort((a,b)=>a-b),last:checkpoints.at(-1),checkpoints,independentForwardBasins:forward};
}
const depth=Number(process.argv[2]||20000);
if(!Number.isSafeInteger(depth)||depth<1)throw Error('expected positive depth');
console.log(JSON.stringify(explore(depth),null,2));
