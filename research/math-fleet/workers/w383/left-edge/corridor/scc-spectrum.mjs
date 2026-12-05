function signed_classes(out,swap){
  const N=out.length,pred=out.map(()=>[]);
  for(let u=0;u<N;u++)for(const v of out[u])pred[v].push(u);
  const seen=new Uint8Array(N),order=[];
  for(let i=0;i<N;i++)if(!seen[i]){
    const st=[[i,0]];seen[i]=1;
    while(st.length){const z=st.at(-1),vs=out[z[0]];
      if(z[1]<vs.length){const v=vs[z[1]++];if(!seen[v]){seen[v]=1;st.push([v,0]);}}
      else{order.push(z[0]);st.pop();}
    }
  }
  const component=new Int32Array(N).fill(-1),period=[],depth=new Int32Array(N).fill(-1);
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a};
  for(let oi=order.length-1;oi>=0;oi--){const r=order[oi];if(component[r]>=0)continue;
    const id=period.length,back=[r];component[r]=id;
    for(let k=0;k<back.length;k++)for(let v of pred[back[k]])if(component[v]<0){component[v]=id;back.push(v);}
    const bfs=[r];depth[r]=0;let g=0;
    for(let j=0;j<bfs.length;j++){const u=bfs[j];for(const v of out[u])if(component[v]===id){
      if(depth[v]<0){depth[v]=depth[u]+1;bfs.push(v);}
      else g=gcd(g,Math.abs(depth[u]+1-depth[v]));
    }} period.push(g);
  }
  let tail=false,eligible=0;const exps=new Set(),unbounded=[];
  const mark=new Uint32Array(N),dist=new Int32Array(N);
  for(let u=0;u<N;u++){const v=swap[u],cid=component[u],g=period[cid];
    if(component[v]!==cid||g===0||(g&(g-1))!==0)continue;
    const shift=((depth[v]-depth[u])%g+g)%g;
    if(2*shift%g!==0)throw Error("invalid involution class");
    if(shift===0){tail=true;unbounded.push(u);continue;}
    const p=g/2,e=Math.log2(p);eligible++;
    const bfs=[u],stamp=u+1;mark[u]=stamp;dist[u]=0;
    for(let k=0;k<bfs.length;k++){const a=bfs[k];
      if(a===v){if(dist[v]!==p)throw Error("wrong class");exps.add(e);break;}
      if(dist[a]===p)continue;
      for(const x of out[a])if(component[x]===cid&&mark[x]!==stamp){mark[x]=stamp;dist[x]=dist[a]+1;bfs.push(x);}
    }
  }
  return {finite:!tail,isolated_if_finite:[...exps].sort((x,y)=>x-y),unbounded_start_count:unbounded.length,
    signed_vertices:N,signed_component_periods:period.sort((a,b)=>a-b),eligible_starts:eligible};
}
function corridor(d) {
  if(!Number.isInteger(d)||d<5||d>63)throw Error("distance bound 5..63");
  // Each Uint32 entry represents 32 successive right-driver histories.
  const expand=new Uint32Array(65536), squeeze=new Uint16Array(65536);
  for(let k=1;k<65536;k++){
    expand[k]=(expand[k>>>1]<<2)|((k&1)?3:0);
    squeeze[k]=(squeeze[k>>>2]<<1)|((k&3)?1:0);
  }
  const spread=(lo,hi)=>expand[(lo>>>(hi?16:0))&65535];
  let a=new Uint32Array([0]),b=new Uint32Array([0xaaaaaaaa]),near,near1;
  for(let r=2;r<=d-2;r++){
    const width=Math.ceil(r/2),N=Math.max(1,2**(width-5)),tab=new Uint32Array(N);
    const am=a.length-1,bm=b.length-1;
    for(let j=0;j<N;j++)tab[j]=spread(a[(j>>>1)&am],j&1)^(b[j&bm]|a[j&am]);
    a=b;b=tab;
    if(r===d-2)near=tab;
  }
  // At every time F_(d-2)=1 implies F_d=T F_(d-2) XOR
  // (F_(d-1) OR F_(d-2))=0. The end-of-word constraint needs no extra bit.
  const width=Math.ceil((d-1)/2),n=2**width,last=n/2,mask=n-1;
  const right=u=>u&1, low=u=>1^((a[(u>>>6)&(a.length-1)]>>>((u>>>1)&31))&1);
  const test=(bits,i)=>(bits[i>>>5]>>>(i&31))&1;
  let list=[];
  if(n<64){
    let alive=new Set();
    for(let w=0;w<n;w++)if((near[0]>>>(w&31))&1)alive.add(w);
    for(;;){let keep=new Set();for(const w of alive)if((alive.has(w>>>1)||alive.has((w>>>1)+last))&&(alive.has((2*w)&mask)||alive.has((2*w+1)&mask)))keep.add(w);
      if(keep.size===alive.size)break;alive=keep;}
    list=[...alive];
  } else {
    const W=n/32,H=W/2;
    let alive=near.length===W?near:new Uint32Array(W);
    const outgoing=new Uint32Array(H),incoming=new Uint32Array(H);
    if(alive!==near)for(let j=0;j<W;j++)alive[j]=near[j&(near.length-1)];
    near=null;b=null;
    let round=0, finishedSparse=false;
    for(;;){
      round++;
      for(let j=0;j<H;j++){
        outgoing[j]=alive[j]|alive[j+H];
        const x=alive[2*j],y=alive[2*j+1];
        incoming[j]=squeeze[x&65535]|(squeeze[x>>>16]<<8)|(squeeze[y&65535]<<16)|(squeeze[y>>>16]<<24);
      }
      let changed=0;
      for(let j=0;j<W;j++){
        const retained=alive[j]&incoming[j&(H-1)]&spread(outgoing[j>>>1],j&1);
        changed|=retained^alive[j]; alive[j]=retained;
      }
      if(changed===0)break;
      // Both incoming and outgoing masks were frozen before this in-place update.
      if(round===6||round%8===0){
        let count=0;
        for(let j=0;j<W;j++){
          let x=alive[j]; x=x-((x>>>1)&0x55555555); x=(x&0x33333333)+((x>>>2)&0x33333333);
          count+=(((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
        }
        if(count<=n/24){
          const sparse=new Uint32Array(count);let len=0;
          for(let j=0;j<W;j++){let x=alive[j];while(x){let u=x&-x;sparse[len++]=32*j+31-Math.clz32(u);x=(x&(x-1))>>>0;}}
          if(len!==count)throw Error("bad core popcount");
          for(;;){
            let kept=0;
            for(let k=0;k<len;k++){
              const h=sparse[k],t=h>>>1,l=(2*h)&mask;
              if((test(alive,t)||test(alive,t+last))&&(test(alive,l)||test(alive,l+1)))sparse[kept++]=h;
              else alive[h>>>5]&=~(1<<(h&31));
            }
            if(kept===len)break;len=kept;
          }
          list=Array.from(sparse.subarray(0,len));finishedSparse=true;break;
        }
      }
    }
    if(!finishedSparse) for(let j=0;j<W;j++){let word=alive[j];while(word!==0){const lowest=word&-word,bit=31-Math.clz32(lowest);list.push(32*j+bit);word=(word&(word-1))>>>0;}}
  }
  const length=list.length;
  const ix=new Map();
  for(let k=0;k<length;k++) ix.set(list[k],k);
  const ed=Array.from({length},()=>[]), pred=Array.from({length},()=>[]);
  for(let k=0;k<length;k++) for(const w of [list[k]>>>1,(list[k]>>>1)+last]) {
    const x=ix.get(w);
    if(x!==undefined){ed[k].push(x);pred[x].push(k);}
  }
  const used=new Uint8Array(length), order=[];
  for(let k=0;k<length;k++) if(!used[k]) {
    used[k]=1; const stack=[[k,0]];
    while(stack.length) {
      const z=stack.at(-1), u=z[0];
      if(z[1]<ed[u].length){const v=ed[u][z[1]++];if(!used[v]){used[v]=1;stack.push([v,0]);}}
      else {order.push(u);stack.pop();}
    }
  }
  const cid=new Int32Array(length);cid.fill(-1);
  const comps=[];
  for(const u of order.reverse()) if(cid[u]<0) {
    const id=comps.length, scope=[u];cid[u]=id;
    for(let k=0;k<scope.length;k++) for(const v of pred[scope[k]]) if(cid[v]<0) {
      cid[v]=id; scope.push(v);
    }
    comps.push(scope);
  }
  const recurrent=comps.filter(c=>c.length>1 || ed[c[0]].includes(c[0]));
  // The two scalar histories must continue with complementary near-driver
  // words for every positive and negative time. Seven-step language filters
  // reject impossible pairs before constructing their product graph.
  function language(adj,invert){
    let words=Array(length).fill(1n);
    for(let step=0;step<7;step++){
      const shift=BigInt(2**step);
      words=adj.map((neighbors,u)=>{let tails=0n;for(const v of neighbors)tails|=words[v];
        return (low(list[u])^invert)?tails<<shift:tails;});
    }
    return words;
  }
  const fwd=language(ed,0),fneg=language(ed,1),past=language(pred,0),pneg=language(pred,1);
  const states=[], pairs=new Map(), key=(u,v)=>u*length+v;
  for(const c of recurrent) for(const u of c) for(const v of c)
    if((fwd[u]&fneg[v])!==0n&&(past[u]&pneg[v])!==0n){pairs.set(key(u,v),states.length);states.push([u,v]);}
  const allProduct=states.length;
  if(allProduct>700000)throw Error("product graph exceeds this run's memory budget");
  const nbr=(i,e)=>{const [u,v]=states[i],out=[];for(const a of e[u])for(const b of e[v]){const x=pairs.get(key(a,b));if(x!==undefined)out.push(x);}return out;};
  const vis=new Uint8Array(allProduct), rev=[];
  for(let k=0;k<allProduct;k++)if(!vis[k]){const ss=[[k,0,nbr(k,ed)]];vis[k]=1;while(ss.length){let w=ss.at(-1),out=w[2];if(w[1]<out.length){const i=out[w[1]++];if(!vis[i]){vis[i]=1;ss.push([i,0,nbr(i,ed)]);}}else{rev.push(w[0]);ss.pop();}}}
  const cc=new Int32Array(allProduct);cc.fill(-1);
  for(let z=rev.length-1;z>=0;z--){let k=rev[z];if(cc[k]>=0)continue;cc[k]=k;let ss=[k];for(let l=0;l<ss.length;l++)for(const i of nbr(ss[l],pred))if(cc[i]<0){cc[i]=k;ss.push(i);}}
  const keep=states.filter(([u,v],i)=>cc[i]===cc[pairs.get(key(v,u))]);
  pairs.clear();states.length=0;
  for(const [u,v] of keep){pairs.set(key(u,v),states.length);states.push([u,v]);}
  if(states.length>16000)throw Error("remaining swap-invariant relation exceeds this run's memory budget");
  // A product path couples the two halves of one period; accumulated parity
  // counts the far driver over both halves, precisely the test for another jump.
  const swapped=states.map(([u,v])=>pairs.get(key(v,u)));
  let rel=states.map(([u,v])=>{
    const targets=new Set(), flip=right(list[u])^right(list[v]);
    for(const a of ed[u]) for(const b of ed[v]){
      const i=pairs.get(key(a,b)); if(i!==undefined)targets.add(2*i+flip);
    }
    return targets;
  });
  const signed=Array.from({length:2*states.length},(_,k)=>[...rel[k>>>1]].map(y=>y^(k&1)));
  const invol=Array.from({length:signed.length},(_,k)=>2*swapped[k>>>1]+(1-(k&1)));
  return {d,core:length,...signed_classes(signed,invol)};
}
const lo=Number(process.argv[2]||5),hi=Number(process.argv[3]||63);
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<5||hi>63||lo>hi)throw Error('require 5≤lo≤hi≤63');
console.log(JSON.stringify(Array.from({length:hi-lo+1},(_,i)=>corridor(lo+i)),null,2));
