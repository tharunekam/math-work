function maximalFreeRectangles(free,block){
 const [,x,y,w,h]=block,areas=[];
 for(const r of free){const [a,b,c,d]=r,R=a+c,T=b+d;
  if(a>=x+w||x>=R||b>=y+h||y>=T){areas.push(r);continue;}
  if(x>a)areas.push([a,b,x-a,d]);if(x+w<R)areas.push([x+w,b,R-x-w,d]);
  if(y>b)areas.push([a,b,c,y-b]);if(y+h<T)areas.push([a,y+h,c,T-y-h]);
 }
 return areas.filter((r,i)=>!areas.some((v,j)=>{if(i===j)return false;const within=v[0]<=r[0]&&v[1]<=r[1]&&r[0]+r[2]<=v[0]+v[2]&&r[1]+r[3]<=v[1]+v[3];return within&&(v[2]*v[3]>r[2]*r[3]||j<i);}));
}

export function completeFixedPerimeter(side,labels,fixed,options={}) {
 const all=(1n<<BigInt(side))-1n,pattern=Array.from({length:side+1},(_,i)=>(1n<<BigInt(i))-1n),rows=Array(side).fill(0n),columns=Array(side).fill(0n),taken=new Set(),widthLimit=(1n<<BigInt(side+1))-1n;
 function trailing(mask){if(!mask)return side;let n=0;while(!(mask&4294967295n)){mask>>=32n;n+=32;}return n+31-Math.clz32(Number((mask&-mask)&4294967295n));}
 function place(t,on){const [,x,y,w,h]=t,m=pattern[w]<<BigInt(x);for(let a=y;a<y+h;a++){if(on){if(rows[a]&m)throw Error("placement overlap");rows[a]|=m;}else rows[a]^=m;}const c=pattern[h]<<BigInt(y);for(let i=x;i<x+w;i++){if(on)columns[i]|=c;else columns[i]^=c;}}
 for(const t of fixed){const [k,x,y,w,h]=t;if(taken.has(k)||!labels.includes(k)||!Number.isInteger(x)||!Number.isInteger(y)||x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("bad fixed oblong");taken.add(k);place(t,true);}
 if(labels.reduce((s,k)=>s+k*(k+1),0)!==side*side)throw Error("wrong complete area");
 const free=labels.filter(k=>!taken.has(k)).sort((a,b)=>b-a),available=new Uint8Array(free.length).fill(1),path=[];
 let nodes=0,capped=false,answer=null,widthStops=0,emptyStops=0,bestDepth=0;
 let axisStops=0,capacityStops=0;
 const lineCache=new Map();
 function runs(bits){
  if(lineCache.has(bits))return lineCache.get(bits);
  let i=0;const out=[];while(i<side){const tail=bits>>BigInt(i);
   if(tail&1n){const m=(all^bits)>>BigInt(i);i+=m?trailing(m):side-i;}
   else{const width=tail?trailing(tail):side-i;out.push(width);i+=width;}
  }
  if(lineCache.size<12000)lineCache.set(bits,out);return out;
 }
 function axisPossible(array,reachable,area){
  const groups=new Map();for(const r of array)groups.set(r,(groups.get(r)??0)+1);
  const counts=new Int32Array(side+1);
  for(const [bits,times]of groups)for(const w of runs(bits)){
   if(!(reachable&(1n<<BigInt(w)))){axisStops++;return false;}
   counts[w]+=times*w;
  }
  let room=0,needed=0;for(let k=side;k>0;k--){room+=counts[k];needed+=area[k];if(room<needed){capacityStops++;return false;}}
  return true;
 }
 function positiveEvents() {
  // Every selected cell has an occupied neighbor (or wall) on each of two perpendicular sides.
  // Its covering unused rectangle must end at the same two grid lines.
  const events=[];
  for(let y=0;y<side;y++){
   const bits=rows[y],empty=all^bits;if(!empty)continue;
   const left=empty&((bits<<1n)|1n),right=empty&((bits>>1n)|(1n<<BigInt(side-1)));
   for(const dy of [1,-1]){
    const neighbor=y-dy<0||y-dy>=side?all:rows[y-dy];if(neighbor===bits)continue;
    for(const dx of [1,-1]){
     let mask=(dx===1?left:right)&neighbor;
     while(mask){
      const bit=mask&-mask,x=trailing(bit);mask^=bit;
      const h=roomAt(columns[x],y,dy),w=roomAt(bits,x,dx);
      events.push({x,y,dx,dy,bound:Math.min(w,h),w,h});
     }
    }
   }
  }
  events.sort((a,b)=>a.bound-b.bound||a.w*a.h-b.w*b.h);
  return events;
 }
 function roomAt(line,start,direction) {
  if(direction===1){const tail=line>>BigInt(start);return tail?trailing(tail):side-start;}
  const below=line&pattern[start+1];if(!below)return start+1;
  // Number of hex digits and the high nibble give the most significant occupied coordinate.
  const hx=below.toString(16),length=4*(hx.length-1)+32-Math.clz32(parseInt(hx[0],16));return start+1-length;
 }
 function optionsAt(event,limit) {
  const out=[];for(let i=0;i<free.length;i++)if(available[i]){const k=free[i];if(k>event.bound)continue;
   for(const w of [k,k+1]){const h=2*k+1-w;if(w>event.w||h>event.h)continue;
    const x=event.dx===1?event.x:event.x-w+1,y=event.dy===1?event.y:event.y-h+1;
    const mask=pattern[w]<<BigInt(x);let clear=true;
    for(let z=y;z<y+h;z++)if(rows[z]&mask){clear=false;break;}
    if(clear){out.push([i,[k,x,y,w,h]]);if(out.length>=limit)return null;}
   }
  }return out;
 }
 let geometricStops=0;
 function sufficientArea(rectangles) {
  // Every surviving rectangle whose sides can fit tile k contributes its cells once.
  // The union must hold the areas of all remaining oblongs at least as large as k.
  const sorted=rectangles.map(r=>[Math.min(r[2],r[3],Math.max(r[2],r[3])-1),r]).sort((a,b)=>b[0]-a[0]);
  const ys=[...new Set(rectangles.flatMap(r=>[r[1],r[1]+r[3]]))].sort((a,b)=>a-b);
  const yi=new Map(ys.map((v,i)=>[v,i])),bins=ys.map(()=>[]);let total=0,index=0,need=0;
  for(let i=0;i<free.length;i++)if(available[i]){
   const k=free[i];need+=k*(k+1);
   while(index<sorted.length&&sorted[index][0]>=k){const r=sorted[index++][1];
    for(let j=yi.get(r[1]);j<yi.get(r[1]+r[3]);j++){
     const intervals=bins[j];let low=r[0],high=low+r[2],pos=0,occupied=0;
     while(pos<intervals.length&&intervals[pos][1]<low)pos++;
     let end=pos;
     while(end<intervals.length&&intervals[end][0]<=high){const [x,z]=intervals[end];occupied+=z-x;low=Math.min(x,low);high=Math.max(z,high);end++;}
     intervals.splice(pos,end-pos,[low,high]);total+=(high-low-occupied)*(ys[j+1]-ys[j]);
    }
   }if(total<need){geometricStops++;return false;}
  }return true;
 }
 function visit(start,rectangles){
  if(answer||capped)return;if(nodes>=(options.cap??3000)){capped=true;return;}nodes++;bestDepth=Math.max(bestDepth,path.length);
  let y=start;while(y<side&&rows[y]===all)y++;
  if(y===side){if(path.length!==free.length)throw Error("area mismatch");answer=[...fixed,...path].map(t=>t.slice());return;}
  const x=trailing(all^rows[y]),right=rows[y]>>BigInt(x),room=right?trailing(right):side-x;
  let reachable=1n;for(let i=0;i<free.length;i++)if(available[i]){const k=BigInt(free[i]);reachable=(reachable|(reachable<<k)|(reachable<<(k+1n)))&widthLimit;}
  if(!(reachable&(1n<<BigInt(room)))){widthStops++;return;}
  const area=new Int32Array(side+1);for(let i=0;i<free.length;i++)if(available[i])area[free[i]]=free[i]*(free[i]+1);
  if(!axisPossible(rows,reachable,area)||!axisPossible(columns,reachable,area))return;
  if(!sufficientArea(rectangles))return;
  let moves=null;
  for(const ev of positiveEvents()){
   const cand=optionsAt(ev,moves?.length??Infinity);if(cand===null)continue;
   if(!cand.length){emptyStops++;return;}moves=cand;
  }
  if(!moves)throw Error("uncovered grid component without a convex corner");
  for(const [i,t] of moves){available[i]=0;path.push(t);place(t,true);visit(y,maximalFreeRectangles(rectangles,t));place(t,false);path.pop();available[i]=1;if(answer||capped)break;}

 }
 let rectangles=[[0,0,side,side]];for(const t of fixed)rectangles=maximalFreeRectangles(rectangles,t);
 visit(0,rectangles);return{geometricStops,status:answer?"packing":capped?"node_limit":"exhausted",nodes,widthStops,axisStops,capacityStops,emptyStops,bestDepth,answer};
}