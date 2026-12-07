export function searchStrip(width,height,labels,options={}) {
 const L=labels.slice().sort((a,b)=>b-a),n=L.length,cap=options.cap??1000000,answerCap=options.answerCap??1;
 let rng=options.seed??0;function rand(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296;}
 const used=new Uint8Array(n),active=[],trace=[],answers=[],stat={events:0,choices:0,area:0,subset:0,stalled:0,boundary:0,areaExact:0,futureLine:0,mandatory:0,areaRejected:0,geometryReject:0,geometryUnknown:0,geometryNodes:0};
 const required=new Set(options.required??[]);
 let limited=false;
 function pushChoice(i,w){const k=L[i];return [i,w,2*k+1-w];}
 function step(y,gap) {
  if(limited||answers.length>=answerCap)return;
  if(++stat.events>cap){limited=true;return;}
  if(y===height){if(L.some((k,i)=>required.has(k)&&!used[i]))return;if(active.length || gap!==width)throw Error("segment endpoint mismatch");answers.push(trace.flat().map(q=>q.slice()));return;}
  const rem=height-y,eps=[],possible=[];let availableArea=0,needed=width*rem;
  for(const [,w,end]of active)needed-=w*(end-y);
  if(L.some((k,i)=>required.has(k)&&!used[i]&&k>rem)){stat.area++;return;}
  if(needed<0)throw Error("area inconsistency");
  for(let i=0;i<n;i++)if(!used[i]&&L[i]<=rem){const k=L[i];possible.push(i);availableArea+=k*(k+1);
   const a=[];if(k+1<=rem&&k<=gap)a.push(pushChoice(i,k));if(k+1<=gap)a.push(pushChoice(i,k+1));
   if(a.length)eps.push(a);
  }
  if(availableArea<needed){stat.area++;return;}
  if(needed%2){stat.areaExact++;return;}
  const mandatory=new Uint8Array(n),prohibited=new Uint8Array(n);
  if(availableArea===needed){for(const i of possible){mandatory[i]=1;stat.mandatory++;}}
  else {
  const A=needed/2,cutoff=(1n<<BigInt(A+1))-1n,prefix=[1n],rev=Array(possible.length+1);
  for(const i of possible){const a=BigInt(L[i]*(L[i]+1)/2),old=prefix[prefix.length-1];prefix.push(((required.has(L[i])?0n:old)|(old<<a))&cutoff);}
  if(!(prefix[possible.length]&(1n<<BigInt(A)))){stat.areaExact++;return;}
  rev[possible.length]=1n<<BigInt(A);for(let j=possible.length-1;j>=0;j--){const i=possible[j],a=BigInt(L[i]*(L[i]+1)/2),right=rev[j+1];
   if(required.has(L[i])||!(prefix[j]&right)){mandatory[i]=1;stat.mandatory++;}else if(!(prefix[j]&(right>>a))){prohibited[i]=1;stat.areaRejected++;}
   rev[j]=(required.has(L[i])?0n:right)|(right>>a);
  }
  }
  for(let j=eps.length-1;j>=0;j--)if(prohibited[eps[j][0][0]])eps.splice(j,1);
  const points=new Set([y,height-1,...active.flatMap(r=>[r[2]-1,r[2]])]);for(const i of possible)if(mandatory[i]){
   for(const z of [height-L[i],height-L[i]-1,y+L[i]-1,y+L[i]])if(z>=y&&z<height)points.add(z);}
  for(const z of points){if(z<y||z>=height)continue;
   const need=width-active.reduce((v,t)=>v+(t[2]>z?t[1]:0),0),wm=(1n<<BigInt(need+1))-1n;
   const avoidHeight=Math.max(z-y,height-1-z);let set=1n;
   for(const i of possible){if(prohibited[i])continue;const k=L[i];let bits=(!mandatory[i]||k<=avoidHeight)?set:0n;
    if(k<=rem)bits|=set<<BigInt(k+1);if(k+1<=rem)bits|=set<<BigInt(k);set=bits&wm;}
   if(!(set&(1n<<BigInt(need)))){stat.futureLine++;return;}
  }
  if(!gap)throw Error("zero free line event");
  if(options.seed){for(let j=eps.length-1;j>0;j--){const t=Math.floor(rand()*(j+1));[eps[t],eps[j]]=[eps[j],eps[t]];}for(const a of eps)if(rand()<0.5)a.reverse();}
  const suffix=Array(eps.length+1);suffix[eps.length]=1n;const mask=(1n<<BigInt(gap+1))-1n;
  for(let j=eps.length-1;j>=0;j--){let b=suffix[j+1];for(const [,w]of eps[j])b|=suffix[j+1]<<BigInt(w);suffix[j]=b&mask;}
  const chosen=[];
  function generation(j,left){
   if(limited||answers.length>=answerCap)return;
   if(!left){
    stat.choices++;if(!y)stat.boundary++;
    for(const [i,w,h]of chosen){if(used[i])throw Error("double use");used[i]=1;active.push([i,w,y+h]);}
    trace.push(chosen.map(([i,w,h])=>[L[i],y,w,h]));
    const ends=active.map(v=>v[2]),next=Math.min(...ends),toRemove=[],back=active.slice();
    for(let i=active.length-1;i>=0;i--)if(active[i][2]===next)toRemove.push(...active.splice(i,1));
    const oldGap=toRemove.reduce((z,p)=>z+p[1],0);
    if(next>height||next<=y)throw Error("nonprogressing vertical sweep");
    let extend=true;
    if(options.recover && (trace.length>=2||next===height)){
     const inputs=trace.flat().map(([k,start,w,h])=>[k,start,w,Math.min(h,next-start)]);
     const recovered=options.recover(width,next,inputs,options.geometryCap??180);
     stat.geometryNodes+=recovered.nodes;
     if(recovered.limited)stat.geometryUnknown++;else if(!recovered.answer){extend=false;stat.geometryReject++;}
    }
    if(extend)step(next,oldGap);
    active.splice(0,active.length,...back.slice(0,back.length-chosen.length));trace.pop();for(const [i]of chosen)used[i]=0;return;
   }
   if(j===eps.length||!(suffix[j]&(1n<<BigInt(left)))){stat.subset++;return;}
   for(const p of eps[j])if(p[1]<=left){chosen.push(p);generation(j+1,left-p[1]);chosen.pop();}
   generation(j+1,left);
  }
  generation(0,gap);
 }
 step(0,width);
 return {width,height,labels:L,stat,limited,status:answers.length?"projection":limited?"limit":"exhausted",answers};
}

export function recoverCoordinates(width,height,projection,cap=1000000){
 const source=projection.map(([k,y,w,h])=>({k,y,w,h})),n=source.length;
 if(source.reduce((z,t)=>z+t.w*t.h,0)!==width*height)throw Error("projection area");
 const groups=[...new Set([0,height,...source.flatMap(x=>[x.y,x.y+x.h])])].sort((a,b)=>a-b);const id=new Map(groups.map((x,i)=>[x,i]));
 const rows=Array(groups.length-1).fill(0n),full=(1n<<BigInt(width))-1n;
 const byLevel=groups.map(y=>source.map((r,i)=>[r,i]).filter(([r])=>r.y===y).map(([,i])=>i).sort((a,b)=>source[b].w-source[a].w));
 for(let j=0;j<rows.length;j++)if(source.reduce((s,r)=>s+(r.y<=groups[j]&&groups[j]<r.y+r.h?r.w:0),0)!==width)throw Error("projection imbalance");
 const positions=Array(n).fill(-1),masks=source.map(r=>(1n<<BigInt(r.w))-1n),last=source.map(r=>id.get(r.y+r.h));
 let count=0,limited=false,answer=null;
 function search(start){
  if(answer||limited)return;if(++count>cap){limited=true;return;}
  while(start<rows.length&&rows[start]===full)start++;
  if(start===rows.length){answer=source.map((q,i)=>[q.k,positions[i],q.y,q.w,q.h]);return;}
  const space=full^rows[start],bit=space&-space,x=bit.toString(2).length-1;
  for(const i of byLevel[start]){const a=source[i],end=last[i];if(positions[i]>=0||x+a.w>width)continue;const m=masks[i]<<BigInt(x);
   let ok=true;for(let j=start;j<end;j++)if(rows[j]&m){ok=false;break;}if(!ok)continue;
   positions[i]=x;for(let j=start;j<end;j++)rows[j]|=m;search(start);
   for(let j=start;j<end;j++)rows[j]^=m;positions[i]=-1;if(limited||answer)return;
  }
 }
 search(0);return{nodes:count,limited,answer};
}

export function squareWithMaximum(side,labels,search,recover,options={}){
 const rows=[],solutions=[];let limit=false;
 for(const largest of labels) {
  if(largest>=side)continue;const pool=labels.filter(k=>k===largest||(k<largest&&k+largest<=side));
  const r=search(side,side,pool,{...options,required:[largest],recover});
  const physical=[];for(const p of r.answers){const z=recover(side,side,p,options.finalCap??1000000);if(z.answer){solutions.push(z.answer);physical.push(z.answer);}}
  rows.push({largest,pool:pool.length,status:r.status,limited:r.limited,stat:r.stat,physical:physical.length});
  if(r.limited||r.answers.length>=(options.answerCap??1))limit=true;
 }
 return{side,limit,rows,solutions};
}

export function checkBoard(W,H,tiles,labels){const cells=new Uint8Array(W*H),seen=new Set();for(const t of tiles){const [k,x,y,w,h]=t;if(!t.every(Number.isInteger)||x<0||y<0||x+w>W||y+h>H||Math.min(w,h)!==k||Math.max(w,h)!==k+1||seen.has(k))throw Error("invalid tile");seen.add(k);for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*W+i]++)throw Error("overlap");}if(cells.some(v=>v!==1)||seen.size!==labels.length||labels.some(k=>!seen.has(k)))throw Error("incomplete cover");return cells.length;}
