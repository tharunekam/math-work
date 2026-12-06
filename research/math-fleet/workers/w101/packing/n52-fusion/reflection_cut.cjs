"use strict";

// Every moved tile is reflected by the same involutive isometry. A pair
// contributes its original overlap if both choices agree. Otherwise both
// mixed choices have the same area. Once one endpoint of each negative
// difference is fixed, the remaining binary energy is an ordinary cut.
function overlap(a,b) {
  return Math.max(0,Math.min(a.x+a.width,b.x+b.width)-Math.max(a.x,b.x))*
    Math.max(0,Math.min(a.y+a.height,b.y+b.height)-Math.max(a.y,b.y));
}
function cost(board) {
  let sum=0;
  for(let i=0;i<board.length;i++)for(let j=0;j<i;j++)sum+=overlap(board[i],board[j]);
  return sum;
}
function mirror(p,g) {
  const {x,y,width:w,height:h}=p;
  switch(g.kind) {
    case "vertical": return {...p,x:g.a-x-w};
    case "horizontal": return {...p,y:g.a-y-h};
    case "diagonal": return {...p,x:y+g.a,y:x-g.a,width:h,height:w};
    case "antidiagonal": return {...p,x:g.a-y-h,y:g.a-x-w,width:h,height:w};
    case "halfturn": return {...p,x:g.a-x-w,y:g.b-y-h};
    default: throw Error("Unknown isometry");
  }
}
function leastCut(n,zero,one,pairs) {
  const s=n,t=n+1,N=n+2,cap=Array.from({length:N},()=>new Int32Array(N));
  for(let v=0;v<n;v++){
    // Source side chooses zero. The smaller term is a constant.
    cap[s][v]=Math.max(0,one[v]-zero[v]);
    cap[v][t]=Math.max(0,zero[v]-one[v]);
  }
  for(const [i,j,w] of pairs){cap[i][j]+=w;cap[j][i]+=w;}
  const pred=new Int32Array(N),q=new Int32Array(N);
  for(;;) {
    pred.fill(-1);pred[s]=s;q[0]=s;let tail=1;
    for(let head=0;head<tail&&pred[t]===-1;head++) {
      const u=q[head];
      for(let v=0;v<N;v++)if(cap[u][v]>0&&pred[v]===-1){pred[v]=u;q[tail++]=v;}
    }
    if(pred[t]===-1)return Array.from(pred.slice(0,n),p=>Number(p===-1));
    let f=Infinity;
    for(let v=t;v!==s;v=pred[v])f=Math.min(f,cap[pred[v]][v]);
    for(let v=t;v!==s;v=pred[v]){const u=pred[v];cap[u][v]-=f;cap[v][u]+=f;}
  }
}
function optimizeReflection(side,board,g,options={}) {
  const moved=board.map(p=>mirror(p,g)),valid=[],position=new Int32Array(board.length).fill(-1);
  for(let i=0;i<moved.length;i++){
    const a=moved[i],p=board[i];
    if(a.x>=0&&a.y>=0&&a.x+a.width<=side&&a.y+a.height<=side&&
      (a.x!==p.x||a.y!==p.y||a.width!==p.width)){
      position[i]=valid.length;valid.push(i);
    }
  }
  const n=valid.length,unary=new Int32Array(n),edges=[];
  let old=0;
  for(let i=0;i<board.length;i++)for(let j=0;j<i;j++){
    const was=overlap(board[i],board[j]);old+=was;
    const u=position[i],v=position[j];
    if(u<0&&v<0)continue;
    const diff=(u>=0?overlap(moved[i],board[j]):overlap(board[i],moved[j]))-was;
    if(!diff)continue;
    if(u<0)unary[v]+=diff;
    else if(v<0)unary[u]+=diff;
    else edges.push([u,v,diff]);
  }
  const sign=Array.from({length:n},()=>-1),cover=[];
  for(;;){
    const degrees=new Int32Array(n);
    for(const [u,v,w] of edges)if(w<0&&sign[u]<0&&sign[v]<0){degrees[u]++;degrees[v]++;}
    let chosen=-1;
    for(let i=0;i<n;i++)if(degrees[i]>0&&(chosen<0||degrees[i]>degrees[chosen]))chosen=i;
    if(chosen<0)break;
    cover.push(chosen);sign[chosen]=0;
  }
  let best=old,bits=Array(n).fill(0),cuts=0;
  const cap=options.maxCover??n;
  if(cover.length>cap)return {complete:false,old,cover:cover.length};
  const fixed=Array.from({length:n},(_,i)=>sign[i]>=0);
  function enumerate(k) {
    if(k<cover.length){
      const v=cover[k];sign[v]=0;enumerate(k+1);sign[v]=1;enumerate(k+1);return;
    }
    const a=new Int32Array(n),b=unary.slice(),positive=[];
    for(const [u,v,w] of edges){
      if(fixed[u]&&fixed[v])continue;
      if(fixed[u]||fixed[v]){
        const x=fixed[u]?u:v,y=fixed[u]?v:u;
        if(sign[x]===0)b[y]+=w;else a[y]+=w;
      }else{
        if(w<0)throw Error("Uncovered negative edge");
        positive.push([u,v,w]);
      }
    }
    const x=leastCut(n,a,b,positive);for(const v of cover)x[v]=sign[v];cuts++;
    let value=old;for(let v=0;v<n;v++)value+=x[v]*unary[v];
    for(const [i,j,w] of edges)if(x[i]!==x[j])value+=w;
    if(value<best){best=value;bits=x;}
  }
  enumerate(0);
  const boardOut=board.map((p,i)=>position[i]>=0&&bits[position[i]]?moved[i]:p);
  if(cost(boardOut)!==best)throw Error("Physical overlap disagrees with cut");
  return {complete:true,old,best,board:boardOut,changed:valid.filter((v,j)=>bits[j]).map(i=>board[i].k),
    cover:cover.length,cuts,eligible:n};
}
module.exports={mirror,cost,overlap,leastCut,optimizeReflection};