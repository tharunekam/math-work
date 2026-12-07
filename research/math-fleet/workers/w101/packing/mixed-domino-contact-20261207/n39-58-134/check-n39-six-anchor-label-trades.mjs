import {readFileSync} from "node:fs";

function fitOrientations(labels, order, secondary, side, seed) {
  const n=order.length, width=labels.length, ranks=new Int16Array(width),endsX=new Int16Array(width),endsY=new Int16Array(width);
  const pathsX=new Uint32Array(width),pathsY=new Uint32Array(width);
  for(let i=0;i<n;i++)ranks[secondary[i]]=i;
  function evaluate(xBits,yBits) {
    let xmax=0,ymax=0,cx=0,cy=0;
    for(let a=0;a<n;a++){
      const i=order[a],bit=1<<i;let x=0,y=0,px=0,py=0;
      for(let b=0;b<a;b++){
        const j=order[b];
        if(ranks[j]<ranks[i]){if(endsX[j]>x){x=endsX[j];px=pathsX[j]}}
        else if(endsY[j]>y){y=endsY[j];py=pathsY[j]}
      }
      endsX[i]=x+labels[i]+Number(Boolean(xBits&bit));
      endsY[i]=y+labels[i]+Number(Boolean(yBits&bit));
      pathsX[i]=px|bit;pathsY[i]=py|bit;
      if(endsX[i]>xmax){xmax=endsX[i];cx=pathsX[i]}
      if(endsY[i]>ymax){ymax=endsY[i];cy=pathsY[i]}
    }
    return [xmax,ymax,cx,cy];
  }
  const all=order.reduce((m,i)=>m|(1<<i),0);let nodes=0;
  function visit(ones,zeros){
    ++nodes;const min=evaluate(ones,zeros);if(min[0]>side||min[1]>side)return null;
    const filled=(seed&~zeros)|ones, cur=evaluate(filled,all^filled);
    if(cur[0]<=side&&cur[1]<=side)return filled;
    const hor=cur[0]>side, path=hor?cur[2]:cur[3];
    let flags=path & (hor?filled:~filled) & ~(ones|zeros) & all;
    while(flags){
      const b=flags&-flags;flags^=b;
      let out=hor?visit(ones,zeros|b):visit(ones|b,zeros);
      if(out!==null)return out;
      if(hor)ones|=b;else zeros|=b;
    }
    return null;
  }
  const mask=visit(0,0);return {mask,nodes};
}



function keepCommon(anchors,near,fit){
 const src=near.allTilesIn135,order=src.order,original=src.orderLabels;
 const rotation=order.rotation.reduce((m,b,i)=>m+(b<<i),0), records=[];
 for(const anchor of anchors){
  const occupied=BigInt("0x"+anchor.mask),rest=Array.from({length:39},(_,i)=>i+1).filter(k=>!(occupied>>BigInt(k-1)&1n));
  const wanted=rest.filter(k=>!original.includes(k)), slots=original.flatMap((k,i)=>rest.includes(k)?[]:[i]),trial=original.slice();
  let tests=0,nodes=0,solution=null;
  function visit(at,pool){
   if(at===slots.length){const v=fit(trial,order.p,order.q,134,rotation);tests++;nodes+=v.nodes;
    if(v.mask!==null)solution={labels:trial.slice(),orientation:v.mask};return;}
   for(const k of pool){trial[slots[at]]=k;visit(at+1,pool.filter(z=>z!==k));if(solution)return;}
  }
  visit(0,wanted);
  records.push({mask:anchor.mask,slots:slots.map(i=>original[i]),imports:wanted,tests,nodes,solution});
 }return records;
}

function codePacking(rect){
 const n=rect.length,left=(a,b)=>a[1]+a[3]<=b[1],below=(a,b)=>a[2]+a[4]<=b[2];
 function sorted(edges){const d=Array(n).fill(0),res=[];for(const a of edges)for(const v of a)d[v]++;
  while(res.length<n){let i=d.findIndex(k=>k===0);if(i<0)return null;d[i]=-1;res.push(i);for(let j of edges[i])d[j]--;}return res;}
 let pos=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&(left(rect[i],rect[j])||below(rect[i],rect[j]))&&!(left(rect[j],rect[i])||below(rect[j],rect[i])))pos[i].push(j);
 let p=sorted(pos);if(!p)throw Error("first order");let neg=Array.from({length:n},()=>[]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){let i=p[a],j=p[b],h=left(rect[i],rect[j]),v=below(rect[i],rect[j]);
  if(!h&&!v)throw Error("orientation clash");if(!v)neg[i].push(j);if(!h)neg[j].push(i);}
 const q=sorted(neg);if(!q)throw Error("second order");return {p,q};
}

function searchOrders(side, seq0, rightOrder, preferred, K, radius, limit, reversed) {
  const n=K.length, ranks=Array(n), seq=reversed?seq0.slice().reverse():seq0;
  (reversed?rightOrder.slice().reverse():rightOrder).forEach((k,i)=>ranks[k]=i);
  const fixedWalls=seq.map((v,i)=>[!seq.slice(i+1).some(k=>ranks[k]>ranks[v]),!seq.slice(i+1).some(k=>ranks[k]<ranks[v])]);
  const opts=preferred.map(v=>K.map((k,i)=>i).filter(i=>Math.abs(K[i]-v)<=radius).sort((i,j)=>Math.abs(K[i]-v)-Math.abs(K[j]-v)));
  const sortedIndices=K.map((_,i)=>i).sort((a,b)=>K[a]-K[b]);
  const futurePrefs=Array.from({length:n+1},(_,i)=>seq.slice(i).map(v=>preferred[v]).sort((a,b)=>a-b));
  const wall=[[],[],[],[]];
  seq.forEach((id,i)=>{const prev=seq.slice(0,i),next=seq.slice(i+1);
    if(!prev.some(v=>ranks[v]<ranks[id]))wall[0].push(id);
    if(!prev.some(v=>ranks[v]>ranks[id]))wall[1].push(id);
    if(!next.some(v=>ranks[v]>ranks[id]))wall[2].push(id);
    if(!next.some(v=>ranks[v]<ranks[id]))wall[3].push(id);
  });
  const indexAt=Array(n);seq.forEach((v,i)=>indexAt[v]=i);
  const xs=new Int16Array(n),ys=new Int16Array(n),rgt=new Int16Array(n),top=new Int16Array(n),slotK=new Int16Array(n);
  const bit=Array.from({length:side+1},(_,i)=>1n<<BigInt(i)), clip=(bit[side]<<1n)-1n, spans=new Map([[0,1n]]);
  function has(mask){if(spans.has(mask))return spans.get(mask);const b=mask&-mask,k=K[31-Math.clz32(b)],t=has(mask^b),v=(t|(t<<BigInt(k))|(t<<BigInt(k+1)))&clip;spans.set(mask,v);return v}
  let nodes=0,cut=false,deep=0;
  function walk(at,rem) {
    if(++nodes>limit){cut=true;return null}deep=Math.max(deep,at);
    const sorted=sortedIndices.filter(i=>rem&(1<<i)).map(i=>K[i]), pending=futurePrefs[at];
    if(sorted.some((k,i)=>Math.abs(k-pending[i])>radius))return null;
    for(let axis=0;axis<4;axis++){
      let need=side,slots=[];
      for(const v of wall[axis]){if(indexAt[v]<at) need-=axis%2===0?top[v]-ys[v]:rgt[v]-xs[v];else slots.push(preferred[v]);}
      slots.sort((a,b)=>a-b);let u=0,v=sorted.length-1,low=0,high=slots.length;
      for(let i=0;i<slots.length;i++){
        const lo=slots[i],hi=slots[slots.length-1-i];
        while(u<sorted.length&&sorted[u]<lo-radius)u++;
        while(v>=0&&sorted[v]>hi+radius)v--;
        if(u===sorted.length||v<0||sorted[u]>lo+radius||sorted[v]<hi-radius)return null;
        low+=sorted[u++];high+=sorted[v--];
      }
      if(need<low||need>high)return null;
    }
    if(at===n)return preferred.map((_,i)=>[slotK[i],xs[i],ys[i],rgt[i]-xs[i],top[i]-ys[i]]);
    let id=seq[at],x=0,y=0;for(let j=0;j<at;j++){let k=seq[j];if(ranks[k]<ranks[id])x=Math.max(x,rgt[k]);else y=Math.max(y,top[k])}
    for(let i of opts[id]){let flag=1<<i;if(!(rem&flag))continue;let k=K[i];
      for(let w=k;w<=k+1;w++){let h=2*k+1-w,R=x+w,T=y+h;if(R>side||T>side||(fixedWalls[at][0]&&R!==side)||(fixedWalls[at][1]&&T!==side))continue;
        let covered=w*h;for(let t=0;t<at;t++){let u=seq[t];covered+=Math.max(0,Math.min(R,rgt[u])-xs[u])*Math.max(0,Math.min(T,top[u])-ys[u]);}
        if(covered!==R*T)continue;xs[id]=x;ys[id]=y;rgt[id]=R;top[id]=T;slotK[id]=k;
        const left=rem^flag, lengths=has(left);
        let feasible=true;
        for(let j=0;j<=at&&feasible;j++){const v=seq[j];let maximal=true;
          for(let d=0;d<=at;d++){const z=seq[d];if(z!==v&&rgt[z]>=rgt[v]&&top[z]>=top[v]){maximal=false;break}}
          if(maximal&&(!(lengths&bit[side-rgt[v]])||!(lengths&bit[side-top[v]])))feasible=false;
        }
        if(feasible){const result=walk(at+1,left);if(result)return result;if(cut)return null;}
      }
    }return null;
  }
  const result=walk(0,(1<<n)-1);
  if(result&&reversed)for(const a of result){a[1]=side-a[1]-a[3];a[2]=side-a[2]-a[4]}
  return {nodes,deep,cut,result};
}

const base=new URL("./",import.meta.url);
const near=JSON.parse(readFileSync(new URL("near-134-packed.json",base),"utf8"));
const report=JSON.parse(readFileSync(new URL("n39-six-anchor-label-trades.json",base),"utf8"));
const rows=keepCommon(report.positiveAnchors,near,fitOrientations);
if(JSON.stringify(rows)!==JSON.stringify(report.keepCommon))throw Error("permutation receipt mismatch");
const first=near.allTilesIn135, original=first.orderLabels;
for(let i=0;i<report.positiveAnchors.length;i++){
  const anchor=report.positiveAnchors[i], K=anchor.tiles.map(t=>t[0]), o=codePacking(anchor.tiles);
  for(const rev of [false,true]){
    const yes=searchOrders(58,o.p,o.q,K,K,0,100000,rev);
    if(!yes.result||yes.cut||yes.nodes!==report.controls[i].nodes[Number(rev)])throw Error("failed positive control");
  }
  const mask=BigInt("0x"+anchor.mask), left=Array.from({length:39},(_,j)=>j+1).filter(k=>!(mask>>BigInt(k-1)&1n));
  const sorted=[...original].sort((a,b)=>a-b);
  const radius=Math.max(...left.map((k,j)=>Math.abs(k-sorted[j])));
  const z=searchOrders(134,first.order.p,first.order.q,original,left,radius,1500000,true), ref=report.nearestLabelRadius[i];
  if(z.nodes!==ref.nodes||z.cut!==ref.capped||z.deep!==ref.maxDepth||z.result)throw Error("incorrect radius replay");
  console.log(anchor.mask,radius,z.nodes,z.cut?"open":"exhausted");
}
