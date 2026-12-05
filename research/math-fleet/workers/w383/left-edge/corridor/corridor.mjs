// Exact necessary conditions on the distance d between two consecutive strict
// left-diagonal period doublings. Run: node corridor.mjs 5 21
function corridor(d) {
  if (!Number.isInteger(d) || d<5 || d>28) throw Error("distance must be in 5..28");
  // Bits of u correspond to j,...,j+d-2.  The bit at j+1 is permanently one.
  // A zero track at j+d-1 requires the two neighboring predecessors to agree.
  const n=2**(d-3), mask=2**(d-1)-1, top=2**(d-2);
  const expand=u=>{
    const mid=(u>>>1)<<2;
    return (u&1)|2|mid|((mid<<1)&top);
  };
  const compress=w=>(((w&(top-1))>>>2)<<1)|(w&1);
  const right=u=>(expand(u) >>> (d-2)) & 1;
  const to=new Int32Array(n), alive=new Uint8Array(n), list=new Uint32Array(n);
  for(let a=0;a<n;a++) {
    const w=expand(a), y=(((w<<2)^((w<<1)|w))&mask)&~1;
    // The as-yet-unknown left driver can put either bit in the next low cell.
    to[a]=((y&2)!==0 && ((y>>>(d-3))&1)===((y>>>(d-2))&1))?compress(y):-1;
    alive[a]=1; list[a]=a;
  }
  let length=n;
  const incoming=new Uint8Array(n/2);
  while(true) {
    incoming.fill(0);
    for(let k=0;k<length;k++) {
      const t=to[list[k]];
      if(t>=0 && (alive[t]||alive[t+1])) incoming[t>>>1]=1;
    }
    let count=0;
    for(let k=0;k<length;k++) {
      const a=list[k], t=to[a];
      if(incoming[a>>>1] && t>=0 && (alive[t]||alive[t+1])) list[count++]=a;
      else alive[a]=0;
    }
    if(count===length)break;
    length=count;
  }
  // Keep only states and transitions on a closed walk. Bi-infinite-core
  // trimming above is an optimization; the following SCC decomposition is exact.
  const ix=new Map();
  for(let k=0;k<length;k++) ix.set(list[k],k);
  const ed=Array.from({length},()=>[]), pred=Array.from({length},()=>[]);
  for(let k=0;k<length;k++) for(const w of [to[list[k]],to[list[k]]+1]) {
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
    if((list[u]^list[v])&1){pairs.set(key(u,v),states.length);states.push([u,v]);}
  if(states.length>16000) throw Error("pair relation too large for this checker");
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
      product:states.length,possible,cycle_start:first.get(hash),cycle_end:e};
    first.set(hash,e);
    possible.push(rel.some((row,i)=>row.has(2*swapped[i]+1)));
    rel=rel.map(row=>{
      const joined=new Set();
      for(const item of row) for(const y of rel[item>>>1]) joined.add(y^(item&1));
      return joined;
    });
  }
}

const lo=Number(process.argv[2]||5), hi=Number(process.argv[3]||28);
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<5||hi>28||lo>hi) throw Error("expected 5 <= lo <= hi <= 28");
const out=[];
for(let d=lo;d<=hi;d++) {
  const x=corridor(d);out.push(x);
  for(let e=0;e<x.cycle_end;e++){
    const expected=(d===5 && e===0)||(d===21 && e===1);
    if(x.possible[e]!==expected) throw Error("unexpected corridor at d="+d+", e="+e);
  }
  if(x.possible.slice(x.cycle_start).some(Boolean)) throw Error("positive recurrent transfer at d="+d);
}
console.log(JSON.stringify({scope:"necessary periodic corridor test; incoming period 2^e; distances 5 through 28",distance_interval:[lo,hi],rows:out},null,2));
