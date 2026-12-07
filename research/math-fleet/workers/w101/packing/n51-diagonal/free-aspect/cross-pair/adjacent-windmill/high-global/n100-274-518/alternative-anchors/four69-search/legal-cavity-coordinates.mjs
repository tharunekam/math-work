export function cavityQuality(side,tiles,k){
 const xs=[...new Set([0,side,...tiles.flatMap(t=>[t[1],t[1]+t[3]])])].sort((a,b)=>a-b);
 const ys=[...new Set([0,side,...tiles.flatMap(t=>[t[2],t[2]+t[4]])])].sort((a,b)=>a-b);
 const nx=xs.length-1, heights=new Int32Array(nx),previous=new Int32Array(nx);
 const lookup=new Map(xs.map((x,i)=>[x,i])), events=new Map();
 for(const [,x,y,w,h]of tiles)for(const [row,d]of [[y,1],[y+h,-1]]){
  if(!events.has(row))events.set(row,[]);events.get(row).push([lookup.get(x),lookup.get(x+w),d]);
 }
 const diff=new Int32Array(nx+1),stack=new Int32Array(nx+1);
 let score=0,area=0,best=null,uncovered=0;
 for(let yIndex=0;yIndex+1<ys.length;yIndex++){
  const y=ys[yIndex],top=ys[yIndex+1],h=top-y;
  for(const [a,b,d]of events.get(y)??[]){diff[a]+=d;diff[b]-=d;}
  let covered=0;for(let i=0;i<nx;i++){
    covered+=diff[i];if(covered>1)throw Error("overlapping positive layout");
    heights[i]=covered?0:heights[i]+h;if(!covered)uncovered+=h*(xs[i+1]-xs[i]);
  }
  let depth=0;
  for(let i=0;i<=nx;i++){
    const v=i===nx?-1:heights[i];
    while(depth&&heights[stack[depth-1]]>v){
      const j=stack[--depth],start=depth?stack[depth-1]+1:0,span=xs[i]-xs[start],height=heights[j];
      if(!height)continue;
      const val=Math.max(Math.min(span,k)*Math.min(height,k+1),Math.min(span,k+1)*Math.min(height,k));
      if(val>score){score=val;best=[xs[start],top-height,span,height];}
      area=Math.max(area,span*height);
    }
    stack[depth++]=i;
  }
 }
 if(uncovered!==k*(k+1))throw Error("bad partial square area");
 return{score,area,uncovered,best};
}

export function randomLegalCoordinates(tiles,orders,side,random){
 const result=tiles.map(t=>t.slice());
 for(const axis of [0,1]){
   const g=orders[axis],n=tiles.length,lengths=result.map(t=>t[3+axis]);
   const hi=lengths.map(x=>side-x);
   for(let i=n-1;i>=0;i--){const u=g.order[i];for(const v of g.output[u])hi[u]=Math.min(hi[u],hi[v]-lengths[u]);}
   const strategy=Math.floor(random()*5);
   for(const u of g.order){
     let lo=0;for(const v of g.input[u])lo=Math.max(lo,result[v][1+axis]+lengths[v]);
     const h=hi[u],r=random();if(lo>h)throw Error("bad coordinate slack");
     result[u][1+axis]=strategy===0?lo:strategy===1?h:strategy===2?(r<0.5?lo:h):Math.floor(lo+r*(h-lo+1));
   }
 }return result;
}