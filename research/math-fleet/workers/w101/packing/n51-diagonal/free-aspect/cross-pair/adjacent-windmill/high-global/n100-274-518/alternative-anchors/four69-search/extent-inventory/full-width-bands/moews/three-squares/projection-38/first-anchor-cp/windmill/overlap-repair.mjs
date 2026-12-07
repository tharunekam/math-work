export function areaInBox(board, side) {
  let overlap=0;
  for(let i=0;i<board.length;i++){
    const [k,x,y,w,h]=board[i];
    if(x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("invalid pose");
    for(let j=0;j<i;j++){const [_,a,b,u,v]=board[j];overlap+=Math.max(0,Math.min(x+w,a+u)-Math.max(x,a))*Math.max(0,Math.min(y+h,b+v)-Math.max(y,b));}
  }
  return overlap;
}
function minCut(n, arcs, source,sink) {
  const head=new Int32Array(n).fill(-1),next=[],to=[],cap=[];
  function add(u,v,c){to.push(v,u);cap.push(c,0);next.push(head[u],head[v]);head[u]=to.length-2;head[v]=to.length-1;}
  for(const [u,v,c] of arcs)add(u,v,c);
  let distance=new Int32Array(n),q=new Int32Array(n),cur=new Int32Array(n),total=0;
  while(true){
    distance.fill(-1);distance[source]=0;q[0]=source;let used=1;
    for(let p=0;p<used;p++){const u=q[p];for(let e=head[u];e>=0;e=next[e])if(cap[e]>0&&distance[to[e]]<0){distance[to[e]]=distance[u]+1;q[used++]=to[e];}}
    if(distance[sink]<0)return{total,sourceSide:distance};
    cur.set(head);
    function flow(u,amount){if(u===sink)return amount;for(let e=cur[u];e>=0;e=next[e]){
      cur[u]=e;const v=to[e];
      if(cap[e]>0&&distance[v]===distance[u]+1){const f=flow(v,Math.min(amount,cap[e]));if(f){cap[e]-=f;cap[e^1]+=f;return f;}}
    }cur[u]=-1;return 0;}
    let f;while((f=flow(source,1e9))>0)total+=f;
  }
}
export function slideGroups(board, membership, side, axis, range, tie) {
  const n=board.length,m=Math.max(...membership)+1,d=1+axis,other=2-axis,span=3+axis,otherSpan=4-axis;
  const origin=Array(m).fill(side),size=Array(m).fill(0),offset=[], arcs=[];
  for(let i=0;i<n;i++)origin[membership[i]]=Math.min(origin[membership[i]],board[i][d]);
  for(let i=0;i<n;i++){offset[i]=board[i][d]-origin[membership[i]];size[membership[i]]=Math.max(size[membership[i]],offset[i]+board[i][span]);}
  const lower=origin.map(x=>Math.max(0,x-range)), upper=origin.map((x,g)=>Math.min(side-size[g],x+range));
  const source=0,sink=1,base=[];let nodes=2;
  for(let g=0;g<m;g++){base[g]=nodes;nodes+=upper[g]-lower[g];for(let t=lower[g]+2;t<=upper[g];t++)arcs.push([base[g]+t-lower[g]-1,base[g]+t-lower[g]-2,1e8]);}
  const code=(g,t)=>t<=lower[g]?source:t>upper[g]?sink:base[g]+t-lower[g]-1;
  function hinge(i,j,price){const a=membership[i],b=membership[j],delta=offset[i]+board[i][span]-offset[j];
    for(let t=lower[b]+1;t<=upper[a]+delta;t++){let u=code(a,t-delta),v=code(b,t);if(u!==v&&u!==sink&&v!==source)arcs.push([u,v,price]);}}
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){if(membership[i]===membership[j])continue;const a=board[i],b=board[j],inter=Math.min(a[other]+a[otherSpan],b[other]+b[otherSpan])-Math.max(a[other],b[other]);if(inter<=0)continue;
    const ab=Math.max(0,a[d]+a[span]-b[d]),ba=Math.max(0,b[d]+b[span]-a[d]),h=Math.min(ab,ba),w=Math.min(a[span],b[span]);
    if(w<h)continue;if(h===ab&&(h<ba||tie()))hinge(i,j,inter);else hinge(j,i,inter);
  }
  const {sourceSide}=minCut(nodes,arcs,source,sink);
  let choice=lower.slice();for(let g=0;g<m;g++)for(let t=lower[g]+1;t<=upper[g];t++)if(sourceSide[code(g,t)]>=0)choice[g]=t;
  return board.map((b,i)=>{const z=b.slice();z[d]=choice[membership[i]]+offset[i];return z;});
}
export function localRepair(board, membership, options={}) {
  const side=options.side??376;let seed=options.seed??1;const random=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296),ranges=options.ranges??[5,11,20,45,100,376];
  let state=board.map(b=>b.slice()),energy=areaInBox(state,side),best=state,bestEnergy=energy,profile=[energy];
  for(let it=0;it<(options.iterations??18)&&bestEnergy>0;it++){
    const radius=ranges[it%ranges.length];
    for(let t=0;t<2;t++){const next=slideGroups(state,membership,side,(it+t)%2,radius,()=>random()<.5),value=areaInBox(next,side);if(value>energy)throw Error("majorizer increased overlap");state=next;energy=value;}
    if(energy<bestEnergy){bestEnergy=energy;best=state;}profile.push(energy);
    if(it%5===4&&bestEnergy>0){state=best.map(z=>z.slice());let g=Math.floor(random()*(1+Math.max(...membership))),d=random()<.5?1:2,ids=Array.from({length:state.length},(_,i)=>i).filter(i=>membership[i]===g);
      const l=Math.min(...ids.map(i=>state[i][d])),u=Math.max(...ids.map(i=>state[i][d]+state[i][d+2])),step=Math.round((random()-.5)*20);
      const delta=Math.max(-l,Math.min(side-u,step));for(const i of ids)state[i][d]+=delta;energy=areaInBox(state,side);
    }
  }return{board:best,energy:bestEnergy,profile};
}
