// A box is a union of whole tiles exactly when all four boundary segments
// follow tile edges. Horizontal and vertical edge runs are merged first.
// Search square boxes and consecutive-side boxes; each interior label is
// recovered by membership of its lower-left tile corner.
export function squareAndOblongSubboards(tiles,side,includeWhole=false) {
 const vertical=new Map(),horizontal=new Map();
 function edge(map,a,u,v){if(!map.has(a))map.set(a,[]);map.get(a).push([u,v]);}
 for(const [,x,y,w,h] of tiles){
  edge(vertical,x,y,y+h);edge(vertical,x+w,y,y+h);
  edge(horizontal,y,x,x+w);edge(horizontal,y+h,x,x+w);
 }
 function merge(map){
  for(const [k,v] of map){const runs=[];for(const [a,b] of v.sort((p,q)=>p[0]-q[0]||p[1]-q[1])){
   const last=runs.at(-1);if(last&&a<=last[1])last[1]=Math.max(last[1],b);else runs.push([a,b]);
  }map.set(k,runs);}
 }
 merge(vertical);merge(horizontal);
 const xs=[...vertical.keys()].sort((a,b)=>a-b),ys=[...horizontal.keys()].sort((a,b)=>a-b),out=[];
 const contains=(runs,a,b)=>runs.some(([u,v])=>u<=a&&b<=v);
 for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){
  const x=xs[i],r=xs[j],w=r-x;
  for(const y of ys){
   if(!contains(horizontal.get(y),x,r))continue;
   for(const h of [w-1,w,w+1]){
    if(h<1||(!includeWhole&&x===0&&y===0&&w===side&&h===side))continue;
    const t=y+h,top=horizontal.get(t);
    if(!top||!contains(top,x,r)||!contains(vertical.get(x),y,t)||!contains(vertical.get(r),y,t))continue;
    let m=0n,count=0,area=0;for(const [k,a,b,c,d] of tiles)if(a>=x&&a<r&&b>=y&&b<t){
      if(a+c>r||b+d>t)throw Error("Boundary crossed tile");
      count++;area+=c*d;m|=1n<<BigInt(k-1);
    }
    if(area!==w*h)throw Error("Incomplete area inside four closed edge runs");
    if(count>1)out.push({w,h,x,y,mask:m.toString(16),count});
   }
  }
 }
 return out;
}