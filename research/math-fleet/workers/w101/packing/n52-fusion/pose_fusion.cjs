"use strict";
const {cost,overlap,leastCut}=require("./reflection_cut.cjs");

// Choose one of two candidate poses per tile. Doubling the four pair costs
// gives an integral unary term on each endpoint and a signed disagreement
// cost. Conditioning a vertex cover of negative edges leaves an exact cut.
function optimizeFusion(side,input,proposal,options={}) {
  const poses=new Map(proposal.map(p=>[p.k,p]));
  if(poses.size!==proposal.length||input.length!==poses.size||new Set(input.map(p=>p.k)).size!==input.length)throw Error("Mismatched inventories");
  const board=input,other=board.map(p=>poses.get(p.k));
  const legal=p=>p&&[p.k,p.x,p.y,p.width,p.height].every(Number.isSafeInteger)&&p.k>0&&p.x>=0&&p.y>=0&&p.width>0&&p.height>0&&p.x+p.width<=side&&p.y+p.height<=side;
  for(let i=0;i<board.length;i++){
    const p=board[i],q=other[i];
    if(!legal(p)||!legal(q)||Math.min(p.width,p.height)!==Math.min(q.width,q.height)||Math.max(p.width,p.height)!==Math.max(q.width,q.height))throw Error("Invalid placement");
  }
  const active=[],position=new Int32Array(board.length).fill(-1);
  for(let i=0;i<board.length;i++){
    const p=board[i],q=other[i];
    if(p.x!==q.x||p.y!==q.y||p.width!==q.width||p.height!==q.height){position[i]=active.length;active.push(i);}
  }
  const n=active.length,unary=new Int32Array(n),edges=[];
  const old=2*cost(board);
  for(let i=0;i<board.length;i++)for(let j=0;j<i;j++){
    const u=position[i],v=position[j];
    if(u<0&&v<0)continue;
    const a=overlap(board[i],board[j]),b=overlap(other[i],board[j]),c=overlap(board[i],other[j]);
    if(u<0){unary[v]+=2*(c-a);continue;}
    if(v<0){unary[u]+=2*(b-a);continue;}
    const d=overlap(other[i],other[j]),w=b+c-a-d;
    unary[u]+=b-c-a+d;unary[v]+=c-b-a+d;
    if(w)edges.push([u,v,w]);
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
  const allOne=old+unary.reduce((a,b)=>a+b,0);
  if(allOne<best){best=allOne;bits.fill(1);}
  const cap=options.maxCover??n;
  if(cover.length>cap)return {complete:false,baseline:old/2,cover:cover.length};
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
  const result=board.map((p,i)=>position[i]>=0&&bits[position[i]]?other[i]:p);
  if(best%2||cost(result)!==best/2)throw Error("Fusion cost disagrees with physical geometry");
  return {complete:true,best:best/2,baseline:old/2,proposal:cost(other),board:result,
    changed:active.filter((_,i)=>bits[i]).map(i=>board[i].k),cuts,cover:cover.length};
}
module.exports={optimizeFusion};
