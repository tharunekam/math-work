export function compileSourceOrders(count, separators) {
  return [0,1].map(axis=>{
    const input=Array.from({length:count},()=>[]),output=Array.from({length:count},()=>[]),degree=Array(count).fill(0);
    for(const edge of separators)if(edge.axis===axis){input[edge.after].push(edge.before);output[edge.before].push(edge.after);degree[edge.after]++;}
    const order=[];for(let i=0;i<count;i++)if(!degree[i])order.push(i);
    for(let h=0;h<order.length;h++)for(const v of output[order[h]])if(--degree[v]===0)order.push(v);
    if(order.length!==count)throw new Error("cyclic source order");
    return{input,output,order};
  });
}

export function mandatoryCores(side, labels, orders) {
  const bounds=[];
  for(let axis=0;axis<2;axis++){
    const g=orders[axis],low=Array(labels.length).fill(0),high=labels.map(k=>side-k);
    for(const tile of g.order)for(const before of g.input[tile])low[tile]=Math.max(low[tile],low[before]+labels[before]);
    for(let i=g.order.length-1;i>=0;i--){const tile=g.order[i];for(const after of g.output[tile])high[tile]=Math.min(high[tile],high[after]-labels[tile]);}
    if(g.order.some(i=>low[i]>high[i]))return{status:"minimum_path",axis,low,high};
    bounds.push({low,high});
  }
  const cores=[];
  for(let i=0;i<labels.length;i++){
    const left=bounds[0].high[i],right=bounds[0].low[i]+labels[i];
    const bottom=bounds[1].high[i],top=bounds[1].low[i]+labels[i];
    if(left<right&&bottom<top)cores.push([i,left,right,bottom,top]);
  }
  return{status:"bounds",bounds,cores};
}

export function freeLattice(side, width, height, cores, domain=null) {
  const xmin=domain?.[0]??0,xmax=domain?.[1]??side-width;
  const ymin=domain?.[2]??0,ymax=domain?.[3]??side-height;
  if(xmin>xmax||ymin>ymax)return{translations:0,example:null,forbidden:0};
  const events=new Map();
  function event(x,lo,hi,change){
    if(!events.has(x))events.set(x,[]);
    events.get(x).push([lo-ymin,hi-ymin,change]);
  }
  let forbidden=0;
  for(const [,left,right,bottom,top] of cores){
    const x0=Math.max(xmin,left-width+1),x1=Math.min(xmax,right-1);
    const y0=Math.max(ymin,bottom-height+1),y1=Math.min(ymax,top-1);
    if(x0>x1||y0>y1)continue;
    event(x0,y0,y1,1);event(x1+1,y0,y1,-1);forbidden++;
  }
  const length=ymax-ymin+1,cover=new Int32Array(4*length+8),occupied=new Int32Array(4*length+8);
  function update(node,low,high,left,right,delta){
    if(left<=low&&high<=right)cover[node]+=delta;
    else{const mid=(low+high)>>1;if(left<=mid)update(2*node,low,mid,left,right,delta);
      if(right>mid)update(2*node+1,mid+1,high,left,right,delta);}
    occupied[node]=cover[node]>0?high-low+1:low===high?0:occupied[2*node]+occupied[2*node+1];
  }
  function freeY(node,low,high){
    if(low===high)return low;
    const mid=(low+high)>>1;
    return occupied[node*2]<mid-low+1?freeY(node*2,low,mid):freeY(node*2+1,mid+1,high);
  }
  if(!events.has(xmin))events.set(xmin,[]);
  if(!events.has(xmax+1))events.set(xmax+1,[]);
  const xs=[...events.keys()].sort((a,b)=>a-b);
  let translations=0,example=null,extremes=null;
  for(let i=0;i+1<xs.length;i++){
    const x=xs[i];
    for(const [lo,hi,change]of events.get(x))update(1,0,length-1,lo,hi,change);
    const free=length-occupied[1];
    translations+=(xs[i+1]-x)*free;
    if(free){
      const yLow=freeY(1,0,length-1)+ymin;
      function lastFree(node,low,high){
        if(low===high)return low;
        const mid=(low+high)>>1;
        return occupied[node*2+1]<high-mid?lastFree(node*2+1,mid+1,high):lastFree(node*2,low,mid);
      }
      const yHigh=lastFree(1,0,length-1)+ymin,finalX=xs[i+1]-1;
      if(!example)example=[x,yLow];
      if(!extremes)extremes={left:[x,yLow],right:[finalX,yLow],bottom:[x,yLow],top:[x,yHigh]};
      extremes.right=[finalX,yLow];
      if(yLow<extremes.bottom[1])extremes.bottom=[x,yLow];
      if(yHigh>extremes.top[1])extremes.top=[x,yHigh];
    }
  }
  return{translations,example,extremes,forbidden};
}

export function freeTileGate(side, labels, orders) {
  const missing=labels.at(-1),bounds=mandatoryCores(side,labels.slice(0,-1),orders);
  if(bounds.status!=="bounds")return bounds;
  const choices=[[missing,missing+1],[missing+1,missing]].map(([w,h])=>({width:w,height:h,...freeLattice(side,w,h,bounds.cores)}));
  return {status:choices.every(c=>!c.translations)?"lattice_blocked":"lattice_survives",
    total:choices.reduce((sum,c)=>sum+c.translations,0),choices,cores:bounds.cores};
}

export function twoFreeLattice(side, first, second, cores) {
  function possibilities(k) {
    return [[k,k+1],[k+1,k]].map(([w,h])=>({w,h,...freeLattice(side,w,h,cores)}));
  }
  const left=possibilities(first),right=possibilities(second);
  const feasible=[];
  for(const a of left)for(const b of right){
    if(!a.translations||!b.translations)continue;
    for(const [whereA, whereB, axis, positive] of [
      ["left","right",0,true],["right","left",0,false],["bottom","top",1,true],["top","bottom",1,false]]){
      const u=a.extremes[whereA],v=b.extremes[whereB],extentA=axis?a.h:a.w,extentB=axis?b.h:b.w;
      if(positive?u[axis]+extentA<=v[axis]:v[axis]+extentB<=u[axis]){
        feasible.push({a:[first,...u,a.w,a.h],b:[second,...v,b.w,b.h],axis,
          separation:positive?v[axis]-u[axis]-extentA:u[axis]-v[axis]-extentB});
      }
    }
  }
  return {status:feasible.length?"two_core_placements":"two_core_blocked",left,right,feasible};
}
