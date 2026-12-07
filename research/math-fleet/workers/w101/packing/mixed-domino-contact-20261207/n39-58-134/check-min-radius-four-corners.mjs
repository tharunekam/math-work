import {readFileSync} from "node:fs";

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
    // Each tile lies on a full horizontal contact chain and a full vertical contact chain.
    const maxH=new Int16Array(n),maxV=new Int16Array(n);
    const maxLabel=sorted[sorted.length-1]??0;
    for(let j=n-1;j>=0;j--){const z=seq[j];let h=0,v=0;
      for(let u=j+1;u<n;u++){const w=seq[u];if(ranks[w]>ranks[z])h=Math.max(h,maxH[w]);else v=Math.max(v,maxV[w]);}
      if(j<at){if(rgt[z]+h<side||top[z]+v<side)return null;
        maxH[z]=rgt[z]-xs[z]+h;maxV[z]=top[z]-ys[z]+v;
      }else{const m=Math.min(maxLabel,preferred[z]+radius)+1;maxH[z]=m+h;maxV[z]=m+v;}
    }
    const startH=new Int16Array(n),startV=new Int16Array(n);
    for(let j=0;j<n;j++){const z=seq[j];let h=0,v=0;
      for(let u=0;u<j;u++){const w=seq[u];if(ranks[w]<ranks[z])h=Math.max(h,startH[w]);else v=Math.max(v,startV[w]);}
      if(h+maxH[z]<side||v+maxV[z]<side)return null;
      if(j<at){startH[z]=rgt[z];startV[z]=top[z];}
      else{const m=Math.min(maxLabel,preferred[z]+radius)+1;startH[z]=h+m;startV[z]=v+m;}
    }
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



function run(anchors,first){
  const rows=[],controls=[];
  for(const a of anchors){
    const own=a.tiles.map(x=>x[0]),o=codePacking(a.tiles),witness=[];
    for(const swapped of [false,true])for(const reversed of [false,true]){
      const r=searchOrders(58,swapped?o.q:o.p,swapped?o.p:o.q,own,own,0,2000,reversed);
      if(r.cut||!r.result)throw Error("missing 58-square control");
      const cells=new Uint8Array(58*58);
      if(r.result.map(t=>t[0]).sort((x,y)=>x-y).join()!==own.slice().sort((x,y)=>x-y).join())throw Error("control labels");
      for(const [k,x,y,w,h] of r.result){
        if(x<0||y<0||x+w>58||y+h>58||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("control bounds");
        for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[58*j+i]++)throw Error("control overlap");
      }
      if(cells.some(x=>x!==1))throw Error("control hole");
      witness.push({swapped,reversed,nodes:r.nodes,cells:3364});
    }
    controls.push({mask:a.mask,results:witness});
    const mask=BigInt("0x"+a.mask),K=Array.from({length:39},(_,i)=>i+1).filter(k=>(mask&(1n<<BigInt(k-1)))===0n);
    const sorted=first.orderLabels.slice().sort((a,b)=>a-b);
    const radius=Math.max(...K.map((k,i)=>Math.abs(k-sorted[i])));
    const z=searchOrders(134,first.order.q,first.order.p,first.orderLabels,K,radius,160000,false);
    if(z.cut||z.result)throw Error("minimum-radius claim failed");
    rows.push({mask:a.mask,radius,reflect:true,reverse:false,...z});
  }
  return {rows,controls};
}

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),"utf8"));
const out=run(read("n39-six-anchor-label-trades.json").positiveAnchors,read("near-134-packed.json").allTilesIn135);
if(JSON.stringify(out)!==JSON.stringify(read("min-radius-four-corners.json")))throw Error("receipt mismatch");
console.log(JSON.stringify(out,null,2));
