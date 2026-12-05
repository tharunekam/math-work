// Exact necessary conditions on the distance d between two consecutive strict
// left-diagonal period doublings. Run: node corridor.mjs 5 21
function corridor(d) {
  if(!Number.isInteger(d)||d<5||d>51)throw Error("distance bound 5..51");
  // f_r(t) is the column r steps left of the permanently zero right boundary.
  // For r>=1 it reads just ceil(r/2) consecutive bits of the far driver.
  let a=new Uint8Array([0]),b=new Uint8Array([0,1]),near,near1,near2;
  for(let r=2;r<=d;r++){
    const width=Math.ceil(r/2),N=2**width,tab=new Uint8Array(N);
    for(let w=0;w<N;w++)tab[w]=a[(w>>>1)&(a.length-1)] ^ (b[w&(b.length-1)]|a[w&(a.length-1)]);
    a=b;b=tab;
    if(r===d-2)near=tab;if(r===d-1)near1=tab;if(r===d)near2=tab;
  }
  const n=b.length,mask=n-1,last=n/2, right=u=>u&1, low=u=>near1[u&(near1.length-1)];
  const alive=new Uint8Array(n), list=new Uint32Array(n);let rawCount=0;
  for(let w=0;w<n;w++)if(near[w&(near.length-1)]&&!near2[w]){alive[w]=1;list[rawCount++]=w;}
  let length=rawCount;
  const incoming=new Uint8Array(n/2);
  while(true){
    incoming.fill(0);
    for(let k=0;k<length;k++){const t=list[k]>>>1;if(alive[t]||alive[t+last])incoming[t]=1;}
    let count=0;
    for(let k=0;k<length;k++){const a=list[k],t=a>>>1;if(incoming[a&(last-1)]&&(alive[t]||alive[t+last]))list[count++]=a;else alive[a]=0;}
    if(count===length)break;length=count;
  }
  // Keep only states and transitions on a closed walk. Bi-infinite-core
  // trimming above is an optimization; the following SCC decomposition is exact.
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

const lo=Number(process.argv[2]||5),hi=Number(process.argv[3]||51);
if(lo<5||hi>51||lo>hi)throw Error("expected 5 <= lo <= hi <= 51");
const rows=[];
for(let d=lo;d<=hi;d++){
 const x=corridor(d);rows.push(x);
 for(let e=0;e<x.cycle_end;e++)
   if(x.possible[e]!==((d===5&&e===0)||(d===21&&e===1)))throw Error("unexpected accepted period at "+d+","+e);
 if(x.possible.slice(x.cycle_start).some(Boolean))throw Error("unbounded accepted exponents at "+d);
}
console.log(JSON.stringify({scope:"temporal predecessor-filter enumeration; consecutive strict doubling gaps d=5..51 and every power-of-two incoming period",rows},null,2));
