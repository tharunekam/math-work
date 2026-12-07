export function weightedOverlap(side,tiles,k,penalties={},random=null) {
 let best=null,total=0,ties=0;
 for(const [w,h]of [[k,k+1],[k+1,k]]){
  const rx=side-w,ry=side-h;
  if(rx<0||ry<0)continue;
  const xs=new Set([0,rx]),ys=new Set([0,ry]);
  for(const [,x,y,a,b]of tiles){
   for(const z of [x-w,x+a-w,x,x+a])if(0<=z&&z<=rx)xs.add(z);
   for(const z of [y-h,y+b-h,y,y+b])if(0<=z&&z<=ry)ys.add(z);
  }
  const X=[...xs].sort((a,b)=>a-b),Y=[...ys].sort((a,b)=>a-b),yi=new Map(Y.map((v,i)=>[v,i]));
  const rows=tiles.map(([label,x,y,a,b])=>{
   const changes=[[y-h,1],[y+b-h,-1],[y,-1],[y+b,1]];
   return {x,a,scale:penalties[label]??1,hAtZero:Math.max(0,Math.min(h,y+b)-Math.max(0,y)),
    slope:changes.reduce((s,[v,t])=>s+(v<=0?t:0),0),d:changes.filter(([v])=>v>0&&v<=ry).map(([v,t])=>[yi.get(v),t])};
  });
  for(const x of X){
   const delta=new Int32Array(Y.length);let value=0,slope=0;
   for(const t of rows){
    const c=(Math.min(x+w,t.x+t.a)-Math.max(x,t.x))*t.scale;
    if(c<=0)continue;value+=c*t.hAtZero;slope+=c*t.slope;
    for(const [i,d]of t.d)delta[i]+=d*c;
   }
   for(let j=0;j<Y.length;j++){
    if(j){value+=(Y[j]-Y[j-1])*slope;slope+=delta[j];}
    if(!best||value<best.weighted){best={weighted:value,pose:[k,x,Y[j],w,h]};ties=1;}
    else if(value===best.weighted&&random&&random()<1/(++ties))best.pose=[k,x,Y[j],w,h];
    total++;
   }
  }
 }
 const [,x,y,w,h]=best.pose,hit=[];
 for(const [l,u,v,a,b]of tiles){
  const area=Math.max(0,Math.min(x+w,u+a)-Math.max(x,u))*Math.max(0,Math.min(y+h,v+b)-Math.max(y,v));
  if(area)hit.push([l,area]);
 }
 if(hit.reduce((s,t)=>s+t[1]*(penalties[t[0]]??1),0)!==best.weighted)throw Error("overlap sweep mismatch");
 return{...best,area:hit.reduce((s,t)=>s+t[1],0),hit,tested:total};
}