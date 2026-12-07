import {readFileSync} from "node:fs";

function feasibleSplits(d,ks){let caps=Array(d+1).fill(0n);caps[0]=1n;let lim=(1n<<BigInt(d+1))-1n;for(let k of ks){let old=caps.slice();for(let l=0;l<=d;l++){let p=old[l];if(!p)continue;for(let e of [k,k+1]){if(l+e<=d)caps[l+e]|=p;caps[l]|=p<<BigInt(e)&lim}}}return caps.map((v,i)=>(v>>BigInt(d-i)&1n)?i:-1).filter(x=>x>=0&&2*x<=d)}

function stripsOK(S,w,h,x,y,labels){
 const widths=[x,S-w-x,y,S-h-y];
 for(const k of labels)if(widths.every(v=>v<k))return false;
 function axis(a,b,c,d){
   const forced=labels.filter(k=>k>c&&k>d);
   if(forced.reduce((m,k)=>m+k*(k+1),0)>S*(a+b))return false;
   const A=forced.filter(k=>k>b),B=forced.filter(k=>k>a);
   if(A.reduce((t,k)=>t+k*(k+1),0)>S*a||B.reduce((t,k)=>t+k*(k+1),0)>S*b)return false;
   if(A.filter(k=>2*k>a).reduce((t,k)=>t+k,0)>S||B.filter(k=>2*k>b).reduce((t,k)=>t+k,0)>S)return false;
   return true;
 }
 return axis(...widths)&&axis(widths[2],widths[3],widths[0],widths[1]);
}

function cutMaxRects(rects, r){
  const [x,y,w,h]=r,next=[];
  for(const box of rects){const [X,Y,W,H]=box;
    if(X>=x+w||x>=X+W||Y>=y+h||y>=Y+H){next.push(box);continue}
    if(X<x)next.push([X,Y,x-X,H]);
    if(x+w<X+W)next.push([x+w,Y,X+W-x-w,H]);
    if(Y<y)next.push([X,Y,W,y-Y]);
    if(y+h<Y+H)next.push([X,y+h,W,Y+H-y-h]);
  }
  return next.filter(([x,y,w,h],i)=>!next.some(([X,Y,W,H],j)=>i!==j&&X<=x&&Y<=y&&x+w<=X+W&&y+h<=Y+H&&(j<i||w!==W||h!==H)));
}

function capacityFits(boxes,labels,mask){
 const dims=boxes.map(([x,y,w,h])=>[x,y,x+w,y+h,Math.min(Math.min(w,h),Math.max(w,h)-1)]);
 const cuts=[...new Set(dims.flatMap(b=>[b[0],b[2]]))].sort((a,b)=>a-b);
 const hist=new Int32Array(136);
 for(let i=0;i+1<cuts.length;i++){
   const x=cuts[i],dx=cuts[i+1]-x,rows=dims.filter(b=>b[0]<=x&&x<b[2]),Y=[...new Set(rows.flatMap(b=>[b[1],b[3]]))].sort((a,b)=>a-b);
   for(let j=0;j+1<Y.length;j++){const y=Y[j];let cap=-1;for(const b of rows)if(b[1]<=y&&y<b[3]&&cap<b[4])cap=b[4];if(cap>=0)hist[cap]+=dx*(Y[j+1]-y);}
 }
 let smallArea=0,forSmall=0,prev=0;
 for(let i=0;i<labels.length;i++)if(mask>>i&1){const k=labels[i];for(;prev<k;prev++)forSmall+=hist[prev];if(forSmall>smallArea)return false;smallArea+=k*(k+1)}
 return true;
}

function completeAround(S,macro,labels,cap){
 const len=labels.length,all=(1<<len)-1,reach=new Map([[0,1n]]),bits=Array.from({length:S+1},(_,k)=>1n<<BigInt(k)),limit=(1n<<BigInt(S+1))-1n;
 const tiles=[macro],picked=[];let nodes=0,limited=false,bestDepth=0;
 function span(mask){if(reach.has(mask))return reach.get(mask);const b=mask&-mask,k=labels[31-Math.clz32(b)],r=span(mask^b),v=(r|r<<BigInt(k)|r<<BigInt(k+1))&limit;reach.set(mask,v);return v}
 function valid(x,y,w,h){return x>=0 && y>=0 && x+w<=S && y+h<=S && !tiles.some(([X,Y,W,H])=>x<X+W&&X<x+w&&y<Y+H&&Y<y+h)}
 function sweep(swap,allowed,corners) {
  const B=swap?tiles.map(([x,y,w,h])=>[y,x,h,w]):tiles;
  const events=[...new Set([0,S,...B.flatMap(t=>[t[1],t[1]+t[3]])])].sort((a,b)=>a-b);
  const layers=[];
  for(let i=0;i+1<events.length;i++){let y=events[i],filled=B.filter(([x,Y,w,h])=>Y<=y&&y<Y+h).sort((a,b)=>a[0]-b[0]),gaps=[],x=0,total=0;
   for(const [X,Y,W,H] of filled){if(X>x){if(!(allowed&bits[X-x]))return false;gaps.push([x,X]);total+=X-x}x=X+W;}
   if(x<S){if(!(allowed&bits[S-x]))return false;gaps.push([x,S]);total+=S-x}if(!(allowed&bits[total]))return false;
   layers.push(gaps);
  }
  if(!swap){for(let i=0;i<layers.length;i++)for(const [l,r]of layers[i]){
   for(const [neighbor,y,dy]of [[layers[i-1]??[],events[i],1],[layers[i+1]??[],events[i+1],-1]]){
    if(!neighbor.some(([a,b])=>a<=l&&l<b))corners.push([l,y,1,dy]);
    if(!neighbor.some(([a,b])=>a<=r-1&&r-1<b))corners.push([r,y,-1,dy]);
   }
  }}return true;
 }
 function visit(rem){
  if(++nodes>cap){limited=true;return null}bestDepth=Math.max(bestDepth,picked.length);if(!rem)return picked.map(t=>t.slice());
  const allowed=span(rem),corners=[];
  if(!sweep(true,allowed,corners)||!sweep(false,allowed,corners))return null;
  let choice=null;
  for(const[X,Y,sx,sy]of corners){const options=[];
   outer:for(let i=len-1;i>=0;i--){const bit=1<<i,k=labels[i];if(!(rem&bit))continue;for(const[w,h]of [[k,k+1],[k+1,k]]){const x=sx===1?X:X-w,y=sy===1?Y:Y-h;if(valid(x,y,w,h))options.push([bit,k,x,y,w,h]);if(choice&&options.length>=choice.length)break outer}}
   if(!options.length)return null;if(!choice||options.length<choice.length)choice=options;
  }if(!choice)throw Error("missing free corner");
  for(const[b,k,x,y,w,h]of choice){tiles.push([x,y,w,h]);picked.push([k,x,y,w,h]);const ans=visit(rem^b);if(ans)return ans;picked.pop();tiles.pop();if(limited)return null;}
  return null;
 }
 const found=visit(all);return {nodes,limited,bestDepth,found};
}

function completeWithCapacity(S,macro,labels,cap){
 const len=labels.length,all=(1<<len)-1,reach=new Map([[0,1n]]),bits=Array.from({length:S+1},(_,k)=>1n<<BigInt(k)),limit=(1n<<BigInt(S+1))-1n;
 const tiles=[macro],picked=[];let nodes=0,limited=false,bestDepth=0;
 function span(mask){if(reach.has(mask))return reach.get(mask);const b=mask&-mask,k=labels[31-Math.clz32(b)],r=span(mask^b),v=(r|r<<BigInt(k)|r<<BigInt(k+1))&limit;reach.set(mask,v);return v}
 function valid(x,y,w,h){return x>=0 && y>=0 && x+w<=S && y+h<=S && !tiles.some(([X,Y,W,H])=>x<X+W&&X<x+w&&y<Y+H&&Y<y+h)}
 function sweep(swap,allowed,corners) {
  const B=swap?tiles.map(([x,y,w,h])=>[y,x,h,w]):tiles;
  const events=[...new Set([0,S,...B.flatMap(t=>[t[1],t[1]+t[3]])])].sort((a,b)=>a-b);
  const layers=[];
  for(let i=0;i+1<events.length;i++){let y=events[i],filled=B.filter(([x,Y,w,h])=>Y<=y&&y<Y+h).sort((a,b)=>a[0]-b[0]),gaps=[],x=0,total=0;
   for(const [X,Y,W,H] of filled){if(X>x){if(!(allowed&bits[X-x]))return false;gaps.push([x,X]);total+=X-x}x=X+W;}
   if(x<S){if(!(allowed&bits[S-x]))return false;gaps.push([x,S]);total+=S-x}if(!(allowed&bits[total]))return false;
   layers.push(gaps);
  }
  if(!swap){for(let i=0;i<layers.length;i++)for(const [l,r]of layers[i]){
   for(const [neighbor,y,dy]of [[layers[i-1]??[],events[i],1],[layers[i+1]??[],events[i+1],-1]]){
    if(!neighbor.some(([a,b])=>a<=l&&l<b))corners.push([l,y,1,dy]);
    if(!neighbor.some(([a,b])=>a<=r-1&&r-1<b))corners.push([r,y,-1,dy]);
   }
  }}return true;
 }
 function visit(rem, boxes){
  if(++nodes>cap){limited=true;return null}bestDepth=Math.max(bestDepth,picked.length);if(!rem)return picked.map(t=>t.slice());
  const allowed=span(rem),corners=[];
  if(!sweep(true,allowed,corners)||!sweep(false,allowed,corners))return null;
  if(!capacityFits(boxes,labels,rem))return null;
  let choice=null;
  for(const[X,Y,sx,sy]of corners){const options=[];
   outer:for(let i=len-1;i>=0;i--){const bit=1<<i,k=labels[i];if(!(rem&bit))continue;for(const[w,h]of [[k,k+1],[k+1,k]]){const x=sx===1?X:X-w,y=sy===1?Y:Y-h;if(valid(x,y,w,h))options.push([bit,k,x,y,w,h]);if(choice&&options.length>=choice.length)break outer}}
   if(!options.length)return null;if(!choice||options.length<choice.length)choice=options;
  }if(!choice)throw Error("missing free corner");
  for(const[b,k,x,y,w,h]of choice){tiles.push([x,y,w,h]);picked.push([k,x,y,w,h]);const ans=visit(rem^b,cutMaxRects(boxes,[x,y,w,h]));if(ans)return ans;picked.pop();tiles.pop();if(limited)return null;}
  return null;
 }
 const found=visit(all,cutMaxRects([[0,0,S,S]],macro));return {nodes,limited,bestDepth,found};
}

const base=new URL("./",import.meta.url);
const data=JSON.parse(readFileSync(new URL("n39-31-rectangle-exclusions.json",base),"utf8"));
const bank=JSON.parse(readFileSync(new URL("../n39-target-rectangle-closure.json",base),"utf8"));
const shapes=bank.rectanglesByArea.filter(q=>q[3].length>=7);
if(shapes.length!==31||data.rows.length!==31)throw Error("incomplete shape bank");
for(const [w,h,m] of shapes){
  const row=data.rows.find(q=>q.shape.join("/")=== [w,h,m].join("/"));
  const K=data.labels.filter(k=>!(BigInt("0x"+m)>>(BigInt(k)-1n)&1n));
  if(!row||K.join()!==row.remaining.join())throw Error("wrong inventory");
  const xs=feasibleSplits(134-w,K),ys=feasibleSplits(134-h,K);
  const positions=xs.flatMap(x=>ys.filter(y=>stripsOK(134,w,h,x,y,K)).map(y=>[x,y]));
  if(positions.length!==row.checks.length)throw Error("translation census");
  for(let i=0;i<positions.length;i++){
    const [x,y]=positions[i], t=row.checks[i], block=[x,y,w,h];
    if(x!==t[0]||y!==t[1])throw Error("translated shape");
    const limit=positions.length<=50?75000:100000;
    const a=completeAround(134,block,K,limit);
    if(a.nodes!==t[2]||a.bestDepth!==t[3]||a.found||a.limited!==(t.length===6))throw Error("incorrect first pass");
    if(a.limited){const b=completeWithCapacity(134,block,K,2000000);if(b.nodes!==t[4]||b.bestDepth!==t[5]||b.found||b.limited)throw Error("incomplete final pass");}
  }
  console.log(w,h,m,positions.length);
}
