/** For fixed positions of all other rectangles, minimize the weighted
 * overlapping area of one tile over every integral pose. The score is bilinear
 * on the grid of pairwise edge contacts, so an optimum is attained at grid
 * vertices. A one-dimensional sweep evaluates all x vertices for each y. */
function bestPose(side,placements,tile,width,height,price,{noise=()=>0,preferred=null}={}) {
  const maxX=side-width,maxY=side-height,other=placements.filter(r=>r&&r[0]!==tile);
  const X=new Set([0,maxX]),Y=new Set([0,maxY]);
  for(const [,x,y,w,h]of other){
    for(const p of [x-width,x+w-width,x,x+w])if(0<p&&p<maxX)X.add(p);
    for(const p of [y-height,y+h-height,y,y+h])if(0<p&&p<maxY)Y.add(p);
  }
  if(preferred){X.add(Math.min(maxX,Math.max(0,preferred[1])));Y.add(Math.min(maxY,Math.max(0,preferred[2])));}
  const xx=[...X].sort((a,b)=>a-b),yy=[...Y].sort((a,b)=>a-b),idx=new Map(xx.map((v,i)=>[v,i]));
  const records=other.map(([id,x,y,w,h])=>({id,y,h,weight:price(tile,id),initial:Math.max(0,Math.min(width,x+w)-x),
    edges:[x-width,x+w-width,x,x+w].map(a=>a<=0?-1:(idx.get(a)??-2))}));
  let best=Infinity,winner=null,rank=Infinity;
  for(const y of yy){const deltas=new Float64Array(xx.length);let initial=0,slope=0;
    for(const r of records){const length=Math.min(y+height,r.y+r.h)-Math.max(y,r.y);if(length<=0)continue;
      const a=length*r.weight;initial+=a*r.initial;
      for(let k=0;k<4;k++){const p=r.edges[k],v=(k===0||k===3)?a:-a;
        if(p===-1)slope+=v;else if(p>=0)deltas[p]+=v;}
    }
    let score=initial;
    for(let j=0;j<xx.length;j++){if(j){score+=slope*(xx[j]-xx[j-1]);slope+=deltas[j];}
      if(score<best){best=score;winner=[tile,xx[j],y,width,height];rank=noise();}
      else if(score===best){const v=noise();if(v<rank){rank=v;winner=[tile,xx[j],y,width,height];}}
    }
  }
  return {score:best,pose:winner};
}
function pairArea(a,b){return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*
                             Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));}
function overlapProfile(rows){let area=0,pairs=[];for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
  const a=pairArea(rows[i],rows[j]);if(a){area+=a;pairs.push([rows[j][0],rows[i][0],a]);}}
  return {area,pairs};}
export {bestPose,pairArea,overlapProfile};