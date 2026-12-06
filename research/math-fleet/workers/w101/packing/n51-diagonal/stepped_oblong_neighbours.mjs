// Apply the inventory-changing stepped oblong exchanges from
// stepped-exchange-orbit.mjs, in either direction and every plane symmetry.
// Plane reflections about the coordinate axes keep the same method valid for
// an arbitrary rectangular donor. All emitted coordinates return to its frame.
export function steppedNeighbours(tiles,maximumLabel=64) {
 const out=new Map();
 const move=(r,op)=>{let [k,x,y,w,h]=r;if(op&4){[x,y]=[y,x];[w,h]=[h,w];}if(op&1)x=-x-w;if(op&2)y=-y-h;return [k,x,y,w,h];};
 const inverse=op=>op&4?4|((op&1)<<1)|((op&2)>>1):op;
 for(let op=0;op<8;op++){
  const T=tiles.map(x=>move(x,op)),byLabel=new Map(T.map(t=>[t[0],t]));
  for(const [s,sx,y,sw,sh] of T)for(const gap of [3,4])for(let reverse=0;reverse<2;reverse++){
   const k=reverse?s-1:s;
   if(k<1||sw!==k+1||sh!==(reverse?k+2:k))continue;
   const x=sx-gap, old=[[k,x+gap,y,k+1,k],[k+gap+1,x,y+k,k+gap+1,k+gap+2]];
   const middle=[[k+1,x+gap,y,k+1,k+2],[k+gap,x,y+k+2,k+gap+1,k+gap]];
   const stripes=gap===3?[[[2,x,y+k,3,2]]]:[[[1,x,y+k,1,2],[2,x+1,y+k,3,2]],[[2,x,y+k,3,2],[1,x+3,y+k,1,2]]];
   for(const extra of stripes){
    const other=middle.concat(extra),src=reverse?other:old,dst=reverse?old:other;
    if(!src.every(t=>{const a=byLabel.get(t[0]);return a&&a.every((v,i)=>v===t[i]);}))continue;
    const removed=new Set(src.map(t=>t[0])),added=new Set(dst.map(t=>t[0]));
    if(added.size!==dst.length||dst.some(([label])=>label<1||label>maximumLabel||byLabel.has(label)&&!removed.has(label)))continue;
    const pieces=T.filter(t=>!removed.has(t[0])).concat(dst).map(t=>move(t,inverse(op)));
    const mask=pieces.reduce((z,t)=>z|1n<<BigInt(t[0]-1),0n).toString(16);
    if(!out.has(mask))out.set(mask,{mask,tiles:pieces,op,gap,k,reverse:!!reverse});
   }
  }
 }
 return [...out.values()];
}