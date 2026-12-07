// Enumerate proper rectangular unions of whole physical oblongs in square witnesses.
// Tile geometry is [short,x,y,width,height]; label k uses hexadecimal bit k-1.
function rectanglePanelIndex(geometry,limit){
 const prefix=(1n<<BigInt(limit))-1n, total=limit*(limit+1)*(limit+2)/3, seeds=new Map;
 for(const [h,s,t] of geometry)if(t&&s*s<=total&&!seeds.has(h))seeds.set(h,[s,t]);
 const shapes=new Map, slots=[], counts={boards:0,rectangles:0,interiorMulti:0,alternatives:0,splices:0};
 function addPanel(shape,mask,recipe){
  let map=shapes.get(shape);if(!map)shapes.set(shape,map=new Map);
  if((mask&~prefix)===0n&&!map.has(mask))map.set(mask,recipe);
 }
 function intervals(ts,axis){
  const wide=ts.length>32, bits=ts.map((_,i)=>wide?1n<<BigInt(i):1<<i);
  const sizes=axis===1?3:4, edges=[...new Set(ts.flatMap(t=>[t[axis],t[axis]+t[sizes]]))].sort((a,b)=>a-b), out=[];
  for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){
   const l=edges[i],r=edges[j];let touch=wide?0n:0,full=wide?0n:0;
   for(let z=0;z<ts.length;z++){const m=ts[z][axis],n=m+ts[z][sizes];if(n>l&&m<r){touch|=bits[z];if(l<=m&&n<=r)full|=bits[z];}}
   out.push([l,r-l,touch,full]);}
  return out;
 }
 for(const [h,[s,ts]] of seeds){
  counts.boards++;
  const fullm=BigInt('0x'+h),actual=ts.reduce((m,t)=>m|1n<<BigInt(t[0]-1),0n);
  if(fullm!==actual||ts.length!==new Set(ts.map(t=>t[0])).size)throw Error('geometry inventory mismatch');
  if(ts.reduce((a,t)=>a+t[3]*t[4],0)!==s*s||ts.some(t=>![t[0],t[0]+1].includes(t[3])||t[3]+t[4]!==2*t[0]+1||t[1]<0||t[2]<0||t[1]+t[3]>s||t[2]+t[4]>s))throw Error('invalid source geometry');
  for(let i=0;i<ts.length;i++)for(let j=i+1;j<ts.length;j++){const a=ts[i],b=ts[j];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4])throw Error('overlapping source');}
  const xs=intervals(ts,1),ys=intervals(ts,2),memos=new Map;
  for(const [x,w,tx,fx] of xs)for(const [y,d,ty,fy] of ys){const bits=tx&ty;if(!bits||bits!==(fx&fy))continue;
   let m=memos.get(bits);if(m===undefined){m=0n;if(typeof bits==='bigint'){for(let i=0;i<ts.length;i++)if(bits&(1n<<BigInt(i)))m|=1n<<BigInt(ts[i][0]-1);}else{let z=bits>>>0;while(z){const b=(z&-z)>>>0;z=(z^b)>>>0;m|=1n<<BigInt(ts[31-Math.clz32(b)][0]-1);}}memos.set(bits,m);}
   const shape=Math.min(w,d)+'x'+Math.max(w,d), recipe=[h,x,y,w,d];counts.rectangles++;
   addPanel(shape,m,recipe);
   if(m!==fullm&&((fullm^m)&~prefix)===0n){slots.push([shape,fullm^m,m,recipe,s]);if((m&(m-1n))!==0n)counts.interiorMulti++;}
  }
 }
 for(const v of shapes.values())counts.alternatives+=v.size;
 return {shapes,slots,counts};
}
function rectangleSplices(index,known){
 const out=new Map(),{counts,shapes,slots}=index;
 for(const [shape,retired,m,recipe,s] of slots){
  for(const [a,source] of shapes.get(shape)||[]){
   if(a===m||(a&retired)!==0n)continue;counts.splices++;
   const n=retired|a,h=n.toString(16);
   if(!known.has(n)&&!out.has(h))out.set(h,[h,s,recipe,source,m.toString(16),a.toString(16)]);
  }
 }
 return [...out.values()];
}
function replaySplice(row,geometry){
 const [h,s,slot,donor]=row,[xh,x,y,w,d]=slot,[yh,l,b,u,v]=donor;
 const xs=geometry.get(xh),ys=geometry.get(yh);if(!xs||!ys||Math.min(w,d)!==Math.min(u,v)||Math.max(w,d)!==Math.max(u,v))throw Error('invalid splice coordinates');
 const subset=(t,X,Y,W,H)=>t[1]>=X&&t[2]>=Y&&t[1]+t[3]<=X+W&&t[2]+t[4]<=Y+H;
 const result=xs.filter(t=>!subset(t,x,y,w,d)).map(t=>[...t]);
 for(const [k,rx,ry,a,e] of ys.filter(t=>subset(t,l,b,u,v))){if(w===u)result.push([k,x+rx-l,y+ry-b,a,e]);else result.push([k,x+ry-b,y+rx-l,e,a]);}
 const bits=result.reduce((m,t)=>m|1n<<BigInt(t[0]-1),0n);if(bits.toString(16)!==h||new Set(result.map(t=>t[0])).size!==result.length||result.reduce((A,t)=>A+t[3]*t[4],0)!==s*s)throw Error('replay mismatch');
 for(let i=0;i<result.length;i++){const a=result[i];if(a[1]<0||a[2]<0||a[1]+a[3]>s||a[2]+a[4]>s)throw Error('outside target');for(let j=i+1;j<result.length;j++){const b=result[j];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4])throw Error('overlap after splice');}}
 return [h,s,result];
}
export { rectanglePanelIndex, rectangleSplices, replaySplice };
