/** Exact best response for one freely rotatable oblong. Prefix sums of the
 * remaining cell multiplicities give its total pairwise intersection area at
 * every integral in-bounds origin. Positive witnesses always undergo a separate
 * pairwise and inventory check. */
export function repairOverlaps(side,labels,initial,turns,seed) {
  function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
  const occ=new Uint16Array(side*side),N=side+1,grid=new Uint32Array(N*N),tiles=new Map(),allowed=new Set(labels);
  if(labels.length!==allowed.size||labels.reduce((s,k)=>s+k*(k+1),0)!==side*side)throw Error("Bad target area");
  function update(tile,delta) {
    const [,x,y,w,h]=tile;
    for(let yy=y;yy<y+h;yy++)for(let xx=x;xx<x+w;xx++)occ[yy*side+xx]+=delta;
  }
  function verify(tile) {
    const [k,x,y,w,h]=tile;
    if(!allowed.has(k)||!tile.every(Number.isSafeInteger)||x<0||y<0||x+w>side||y+h>side||
      Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("Invalid pose");
  }
  for(const tile of initial){verify(tile);if(tiles.has(tile[0]))throw Error("Duplicate label");tiles.set(tile[0],tile.slice());update(tile,1);}
  function bestPose(k,old){
    for(let y=0;y<side;y++){
      let sum=0;const p=y*N,q=(y+1)*N,at=y*side;
      for(let x=0;x<side;x++){sum+=occ[at+x];grid[q+x+1]=grid[p+x+1]+sum;}
    }
    let best=Infinity,choice=null,ties=0;
    for(const [w,h] of [[k,k+1],[k+1,k]]){
      for(let y=0;y<=side-h;y++){const lower=y*N,upper=(y+h)*N;
        for(let x=0;x<=side-w;x++){
          const score=grid[upper+x+w]-grid[upper+x]-grid[lower+x+w]+grid[lower+x];
          if(score<best){best=score;choice=[k,x,y,w,h];ties=1;}
          else if(score===best&&rand()<1/++ties)choice=[k,x,y,w,h];
        }
      }
    }
    if(!choice)throw Error("No valid placement");return {choice,best};
  }
  const absent=labels.filter(k=>!tiles.has(k)).sort((a,b)=>b-a);
  for(const k of absent){const {choice}=bestPose(k);tiles.set(k,choice);update(choice,1);}
  function charges(){
    const t=[...tiles.values()],cost=new Map(labels.map(k=>[k,0]));let sum=0;
    for(let j=0;j<t.length;j++){const [k,x,y,w,h]=t[j];for(let i=0;i<j;i++){
      const [v,X,Y,W,H]=t[i],over=Math.max(0,Math.min(x+w,X+W)-Math.max(x,X))*Math.max(0,Math.min(y+h,Y+H)-Math.max(y,Y));
      if(over){sum+=over;cost.set(k,cost.get(k)+over);cost.set(v,cost.get(v)+over);}
    }}return {sum,cost};
  }
  let score=charges(),bestOverlap=score.sum,best=[...tiles.values()],stale=0,performed=0;
  const improve=[];
  for(let step=0;step<turns&&bestOverlap;step++){
    performed++;
    // Once settled, displace a conflict endpoint so the next exact responses
    // can reach an adjacent family of layouts. Preserve the best full layout.
    if(stale>=25){
      const active=labels.filter(k=>score.cost.get(k)>0),k=active[Math.floor(rand()*active.length)],prev=tiles.get(k);
      const flip=rand()<.25,w=flip?prev[4]:prev[3],h=flip?prev[3]:prev[4];
      const dx=Math.round((rand()-.5)*Math.max(5,k)),dy=Math.round((rand()-.5)*Math.max(5,k));
      const next=[k,Math.max(0,Math.min(side-w,prev[1]+dx)),Math.max(0,Math.min(side-h,prev[2]+dy)),w,h];
      update(prev,-1);tiles.set(k,next);update(next,1);score=charges();stale=0;
    }
    const positive=labels.filter(k=>score.cost.get(k)>0);
    if(!positive.length)throw Error("Inconsistent overlap bookkeeping");
    const k=positive[Math.floor(rand()*positive.length)],old=tiles.get(k);update(old,-1);
    const {choice,best:min}=bestPose(k,old);
    if(min>score.cost.get(k))throw Error("The previous pose must be admissible");
    tiles.set(k,choice);update(choice,1);const next=charges();
    if(next.sum!==score.sum-score.cost.get(k)+min)throw Error("Prefix scoring mismatch");
    score=next;
    if(score.sum<bestOverlap){bestOverlap=score.sum;best=[...tiles.values()];improve.push([step+1,bestOverlap]);stale=0;}else stale++;
  }
  for(const t of best)verify(t);
  return {status:bestOverlap?"partial":"witness",overlap:bestOverlap,performed,coordinates:best,improve};
}
