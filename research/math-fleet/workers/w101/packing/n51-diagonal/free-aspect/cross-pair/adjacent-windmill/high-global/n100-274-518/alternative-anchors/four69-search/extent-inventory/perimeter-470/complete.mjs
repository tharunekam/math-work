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
 function visit(start){
  if(answer||capped)return;if(nodes>=(options.cap??3000)){capped=true;return;}nodes++;bestDepth=Math.max(bestDepth,path.length);
  let y=start;while(y<side&&rows[y]===all)y++;
  if(y===side){if(path.length!==free.length)throw Error("area mismatch");answer=[...fixed,...path].map(t=>t.slice());return;}
  const x=trailing(all^rows[y]),right=rows[y]>>BigInt(x),room=right?trailing(right):side-x;
  let reachable=1n;for(let i=0;i<free.length;i++)if(available[i]){const k=BigInt(free[i]);reachable=(reachable|(reachable<<k)|(reachable<<(k+1n)))&widthLimit;}
  if(!(reachable&(1n<<BigInt(room)))){widthStops++;return;}
  const area=new Int32Array(side+1);for(let i=0;i<free.length;i++)if(available[i])area[free[i]]=free[i]*(free[i]+1);
  if(!axisPossible(rows,reachable,area)||!axisPossible(columns,reachable,area))return;
  let any=false;
  for(let i=0;i<free.length&&!capped&&!answer;i++)if(available[i]){
   const k=free[i];if(k>room||k>side-y)continue;
   for(const w of [k,k+1]){const h=2*k+1-w;if(w>room||y+h>side)continue;
    const m=pattern[w]<<BigInt(x);let good=true;
    for(let j=y+1;j<y+h;j++)if(rows[j]&m){good=false;break;}
    if(!good)continue;
    any=true;const t=[k,x,y,w,h];available[i]=0;path.push(t);for(let j=y;j<y+h;j++)rows[j]|=m;
    const vMask=pattern[h]<<BigInt(y);for(let j=x;j<x+w;j++)columns[j]|=vMask;
    visit(y);for(let j=x;j<x+w;j++)columns[j]^=vMask;for(let j=y;j<y+h;j++)rows[j]^=m;path.pop();available[i]=1;
    if(answer||capped)break;
   }
  }
  if(!any)emptyStops++;
 }
 visit(0);return{status:answer?"packing":capped?"node_limit":"exhausted",nodes,widthStops,axisStops,capacityStops,emptyStops,bestDepth,answer};
}