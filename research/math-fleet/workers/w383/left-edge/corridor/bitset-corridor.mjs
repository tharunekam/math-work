#!/usr/bin/env node
// Rebuild all necessary temporal filters using a packed truth table and bitset
// de Bruijn trimming. Temporal word histories occupy ceil((d-1)/2) bits.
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
  for(let r=2;r<=d-1;r++){
    const width=Math.ceil(r/2),N=Math.max(1,2**(width-5)),tab=new Uint32Array(N);
    const am=a.length-1,bm=b.length-1;
    for(let j=0;j<N;j++)tab[j]=spread(a[(j>>>1)&am],j&1)^(b[j&bm]|a[j&am]);
    a=b;b=tab;
    if(r===d-2)near=tab; if(r===d-1)near1=tab;
  }
  // At every time F_(d-2)=1 implies F_d=T F_(d-2) XOR
  // (F_(d-1) OR F_(d-2))=0. The end-of-word constraint needs no extra bit.
  const width=Math.ceil((d-1)/2),n=2**width,last=n/2,mask=n-1;
  const right=u=>u&1, low=u=>(near1[(u>>>5)&(near1.length-1)]>>>(u&31))&1;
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
    let alive=new Uint32Array(W),fresh=new Uint32Array(W);
    const outgoing=new Uint32Array(H),incoming=new Uint32Array(H);
    for(let j=0;j<W;j++)alive[j]=near[j&(near.length-1)];
    for(;;){
      for(let j=0;j<H;j++){
        outgoing[j]=alive[j]|alive[j+H];
        const x=alive[2*j],y=alive[2*j+1];
        incoming[j]=squeeze[x&65535]|(squeeze[x>>>16]<<8)|(squeeze[y&65535]<<16)|(squeeze[y>>>16]<<24);
      }
      let changed=0;
      for(let j=0;j<W;j++){
        const retained=alive[j]&incoming[j&(H-1)]&spread(outgoing[j>>>1],j&1);
        fresh[j]=retained; changed|=retained^alive[j];
      }
      if(changed===0)break;
      [alive,fresh]=[fresh,alive];
    }
    for(let j=0;j<W;j++){let word=alive[j];while(word!==0){const lowest=word&-word,bit=31-Math.clz32(lowest);list.push(32*j+bit);word=(word&(word-1))>>>0;}}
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
  const states=[], pairs=new Map(), key=(u,v)=>u*length+v;
  for(const c of recurrent) for(const u of c) for(const v of c)
    if(low(list[u])!==low(list[v])){pairs.set(key(u,v),states.length);states.push([u,v]);}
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
  const first=new Map(),possible=[];
  for(let e=0;;e++) {
    const hash=rel.map(row=>[...row].sort((a,b)=>a-b).join(",")).join("|");
    if(first.has(hash)) return {d,core:length,recurrent:recurrent.map(c=>c.length).sort((a,b)=>a-b),
      product:allProduct,swap_invariant:states.length,possible,cycle_start:first.get(hash),cycle_end:e};
    first.set(hash,e);
    possible.push(rel.some((row,i)=>row.has(2*swapped[i]+1)));
    rel=rel.map(row=>{
      const joined=new Set();
      for(const item of row) for(const y of rel[item>>>1]) joined.add(y^(item&1));
      return joined;
    });
  }
}


const lo=Number(process.argv[2]||5),hi=Number(process.argv[3]||54);
const out=[];
for(let d=lo;d<=hi;d++) out.push(corridor(d));
console.log(JSON.stringify(out,null,2));
