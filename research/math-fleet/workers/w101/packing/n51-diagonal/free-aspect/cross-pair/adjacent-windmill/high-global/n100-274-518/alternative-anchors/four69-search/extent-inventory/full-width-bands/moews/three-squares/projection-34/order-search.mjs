export function searchBoardOrders(side,initial,seed,budget) {
 const n=initial.length,rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296;},integer=m=>Math.floor(rng()*m);
 const ix=Array.from({length:n},(_,i)=>i).sort((i,j)=>initial[i][1]-initial[j][1]||initial[i][2]-initial[j][2]),iy=Array.from({length:n},(_,i)=>i).sort((i,j)=>initial[i][2]-initial[j][2]||initial[i][1]-initial[j][1]);
 const d=new Uint8Array(n*n),k=initial.map(t=>t[0]),w=initial.map(t=>t[3]),h=initial.map(t=>t[4]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const A=initial[i],B=initial[j],gx=Math.max(B[1]-A[1]-A[3],A[1]-B[1]-B[3]),gy=Math.max(B[2]-A[2]-A[4],A[2]-B[2]-B[4]);
  if(gx<0&&gy<0)throw Error("overlapping source");d[i*n+j]=d[j*n+i]=gx<0?1:gy<0?0:Number(rng()<.5);}
 const x=new Int16Array(n),y=new Int16Array(n),state={W:0,H:0,secondary:0};
 function place(){x.fill(0);y.fill(0);let W=0,H=0;for(let a=0;a<n;a++){const i=ix[a],j=iy[a],R=x[i]+w[i],T=y[j]+h[j];if(R>W)W=R;if(T>H)H=T;
   for(let b=a+1;b<n;b++){const u=ix[b],v=iy[b];if(!d[i*n+u]&&x[u]<R)x[u]=R;if(d[j*n+v]&&y[v]<T)y[v]=T;}}
  state.W=W;state.H=H;let near=0;for(let i=0;i<n;i++){const ex=Math.max(0,x[i]+w[i]-side+6),ey=Math.max(0,y[i]+h[i]-side+6);near+=ex*ex+ey*ey;}
  state.secondary=near;return 110*(Math.max(0,W-side)+Math.max(0,H-side))+30*Math.max(0,Math.max(W,H)-side)+near*.01;}
 const snapshot=()=>[ix.slice(),iy.slice(),d.slice(),k.slice(),w.slice(),h.slice()],restore=a=>{for(const [i,b]of [ix,iy,d,k,w,h].entries())for(let j=0;j<b.length;j++)b[j]=a[i][j];};
 let cost=place(),bestCost=cost,best=snapshot(),bestTiles=initial,visits=0;
 function geometry(){return k.map((l,i)=>[l,x[i],y[i],w[i],h[i]]);}
 bestTiles=geometry();for(let z=0;z<budget;z++){if(z&&z%2500===0){restore(best);cost=place();}
  const t=z%2500/2500,heat=8+(1-t)*(1-t)*70,r=rng(),i=integer(n),j=integer(n);if(i===j)continue;let undo;
  if(r<.20){[w[i],h[i]]=[h[i],w[i]];undo=()=>{[w[i],h[i]]=[h[i],w[i]];};}
  else if(r<.45){if(rng()<.82&&Math.abs(k[i]-k[j])>10)continue;[k[i],k[j]]=[k[j],k[i]];[w[i],w[j]]=[w[j],w[i]];[h[i],h[j]]=[h[j],h[i]];undo=()=>{[k[i],k[j]]=[k[j],k[i]];[w[i],w[j]]=[w[j],w[i]];[h[i],h[j]]=[h[j],h[i]];};}
  else if(r<.88){d[i*n+j]^=1;d[j*n+i]^=1;undo=()=>{d[i*n+j]^=1;d[j*n+i]^=1;};}
  else{const order=rng()<.5?ix:iy,b=Math.min(n-1,Math.max(0,i+(rng()<.5?-1:1)*(1+integer(5))));if(i===b)continue;[order[i],order[b]]=[order[b],order[i]];undo=()=>{[order[i],order[b]]=[order[b],order[i]];};}
  const cc=place();visits++;if(cc<bestCost){bestCost=cc;best=snapshot();bestTiles=geometry();if(state.W<=side&&state.H<=side)break;}
  if(cc<=cost||rng()<Math.exp((cost-cc)/heat)){cost=cc;}else undo();}
 return{bestCost,visits,board:bestTiles,extents:[Math.max(...bestTiles.map(t=>t[1]+t[3])),Math.max(...bestTiles.map(t=>t[2]+t[4]))]};
}

export function searchInteriorOrders(side,initial,seed,budget) {
 const n=initial.length,rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296;},integer=m=>Math.floor(rng()*m);
 const ix=Array.from({length:n},(_,i)=>i).sort((i,j)=>initial[i][1]-initial[j][1]||initial[i][2]-initial[j][2]),iy=Array.from({length:n},(_,i)=>i).sort((i,j)=>initial[i][2]-initial[j][2]||initial[i][1]-initial[j][1]);
 const d=new Uint8Array(n*n),k=initial.map(t=>t[0]),w=initial.map(t=>t[3]),h=initial.map(t=>t[4]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const A=initial[i],B=initial[j],gx=Math.max(B[1]-A[1]-A[3],A[1]-B[1]-B[3]),gy=Math.max(B[2]-A[2]-A[4],A[2]-B[2]-B[4]);
  if(gx<0&&gy<0)throw Error("overlapping source");d[i*n+j]=d[j*n+i]=gx<0?1:gy<0?0:Number(rng()<.5);}
 const x=new Int16Array(n),y=new Int16Array(n),state={W:0,H:0,secondary:0};
 function place(){x.fill(0);y.fill(0);let W=0,H=0;for(let a=0;a<n;a++){const i=ix[a],j=iy[a],R=x[i]+w[i],T=y[j]+h[j];if(R>W)W=R;if(T>H)H=T;
   for(let b=a+1;b<n;b++){const u=ix[b],v=iy[b];if(!d[i*n+u]&&x[u]<R)x[u]=R;if(d[j*n+v]&&y[v]<T)y[v]=T;}}
  state.W=W;state.H=H;let near=0;for(let i=0;i<n;i++){const ex=Math.max(0,x[i]+w[i]-side+6),ey=Math.max(0,y[i]+h[i]-side+6);near+=ex*ex+ey*ey;}
  let margin=0;for(let i=0;i<n;i++)if(k[i]===16||k[i]===22){const dh=Math.max(0,28-x[i])+Math.max(0,x[i]+w[i]+28-side),dv=Math.max(0,28-y[i])+Math.max(0,y[i]+h[i]+28-side);margin+=dh+dv;}
 state.margin=margin;state.secondary=near;return 48*margin+110*(Math.max(0,W-side)+Math.max(0,H-side))+30*Math.max(0,Math.max(W,H)-side)+near*.01;}
 const snapshot=()=>[ix.slice(),iy.slice(),d.slice(),k.slice(),w.slice(),h.slice()],restore=a=>{for(const [i,b]of [ix,iy,d,k,w,h].entries())for(let j=0;j<b.length;j++)b[j]=a[i][j];};
 let cost=place(),bestCost=cost,best=snapshot(),bestTiles=initial,visits=0;
 function geometry(){return k.map((l,i)=>[l,x[i],y[i],w[i],h[i]]);}
 bestTiles=geometry();for(let z=0;z<budget;z++){if(z&&z%2500===0){restore(best);cost=place();}
  const t=z%2500/2500,heat=8+(1-t)*(1-t)*70,r=rng(),i=integer(n),j=integer(n);if(i===j)continue;let undo;
  if(r<.20){[w[i],h[i]]=[h[i],w[i]];undo=()=>{[w[i],h[i]]=[h[i],w[i]];};}
  else if(r<.45){if(rng()<.80&&Math.abs(k[i]-k[j])>22)continue;[k[i],k[j]]=[k[j],k[i]];[w[i],w[j]]=[w[j],w[i]];[h[i],h[j]]=[h[j],h[i]];undo=()=>{[k[i],k[j]]=[k[j],k[i]];[w[i],w[j]]=[w[j],w[i]];[h[i],h[j]]=[h[j],h[i]];};}
  else if(r<.88){d[i*n+j]^=1;d[j*n+i]^=1;undo=()=>{d[i*n+j]^=1;d[j*n+i]^=1;};}
  else{const order=rng()<.5?ix:iy,b=Math.min(n-1,Math.max(0,i+(rng()<.5?-1:1)*(1+integer(5))));if(i===b)continue;[order[i],order[b]]=[order[b],order[i]];undo=()=>{[order[i],order[b]]=[order[b],order[i]];};}
  const cc=place();visits++;if(cc<bestCost){bestCost=cc;best=snapshot();bestTiles=geometry();if(state.W<=side&&state.H<=side&&state.margin===0)break;}
  if(cc<=cost||rng()<Math.exp((cost-cc)/heat)){cost=cc;}else undo();}
 return{bestCost,visits,board:bestTiles,extents:[Math.max(...bestTiles.map(t=>t[1]+t[3])),Math.max(...bestTiles.map(t=>t[2]+t[4]))]};
}
