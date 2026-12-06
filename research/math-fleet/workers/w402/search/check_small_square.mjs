import { createHash } from 'node:crypto';

function squareSmallCase(order, exceptional) {
  const ring = Array.from({length:8},(_,i)=>[i,(i+1)%8]);
  const adjacency = Array(order).fill(0);
  function flip(a,b) { adjacency[a]^=1<<b; adjacency[b]^=1<<a; }
  for(const [a,b] of ring)flip(a,b);
  const base=adjacency.slice(), index=(a,b)=>Math.min(a,b)*order+Math.max(a,b);
  const cache=new Map(), rows=[];
  const vertices=Array.from({length:order},(_,i)=>i);
  const neighbor=(u,v)=>(adjacency[u]&(1<<v))!==0;
  function path3(u,v) {
    for(const a of vertices) if(a!==v && neighbor(u,a)) {
      for(const b of vertices) if(b!==u && neighbor(a,b) && neighbor(b,v)) return [a,b];
    }
    return null;
  }
  function visit() {
    const key=adjacency.join(",");
    if(cache.has(key))return cache.get(key);
    let best=Infinity,pivot=-1,seen=[],closing=[];
    for (const u of vertices) {
      const adjacent = vertices.filter(v=>neighbor(u,v)), required=u===exceptional?2:3;
      if(adjacent.length>=required)continue;
      const eligible=vertices.filter(v=>v!==u&&!neighbor(u,v));
      const paths=Array.from({length:order},()=>null);
      for(const v of eligible)paths[v]=path3(u,v);
      const free=eligible.filter(v=>!paths[v]);
      const slack=adjacent.length+free.length-required;
      if(slack>=best)continue;
      pivot=u; best=slack; seen=adjacent.concat(free.slice(0,required-1-adjacent.length));closing=paths;
      if(best<0)break;
    }
    if(pivot<0)throw Error("counterexample to the proposed order");
    const actions=Array(order).fill(null);
    for(const v of vertices) if(v!==pivot&&!seen.includes(v)) {
      if(closing[v])actions[v]=closing[v];
      else{flip(pivot,v);actions[v]=visit();flip(pivot,v)}
    }
    const chords=[];
    for(const a of vertices) for(const b of vertices) if(a<b&&neighbor(a,b)&&!(base[a]&(1<<b)))chords.push(index(a,b));
    const id=rows.length;
    rows.push({pivot,seen,actions,chords});cache.set(key,id);
    return id;
  }
  const root=visit();
  return {order,exceptional,ring,rows,root};
}

function auditSquareCase(c) {
  const key=(u,v)=>Math.min(u,v)*c.order+Math.max(u,v);
  const base=new Set(c.ring.map(([u,v])=>key(u,v)));
  if(c.root!==c.rows.length-1||c.rows[c.root].chords.length||base.size!==8)throw Error("invalid cycle root");
  for(let i=0;i<8;i++)if(!base.has(key(i,(i+1)%8)))throw Error("root cycle does not follow its labels");
  const count={order:c.order,exceptional:c.exceptional,rows:c.rows.length,extensions:0,squares:0,earlier:0};
  for(let idx=0;idx<c.rows.length;idx++){
    const row=c.rows[idx],u=row.pivot;
    if(u<0||u>=c.order||row.seen.length>=(u===c.exceptional?2:3)||row.actions.length!==c.order)throw Error("pivot or quota changed");
    const pres=new Set([...base,...row.chords]);
    for(let j=0;j<c.order;j++){
      if(j===u||row.seen.includes(j))continue;
      const outcome=row.actions[j],augmented=e=>e===key(u,j)||pres.has(e);
      count.extensions++;
      if(Array.isArray(outcome)){
        const [a,b]=outcome;
        if(outcome.length!==2||new Set([u,a,b,j]).size!==4||!augmented(key(u,a))||!augmented(key(b,a))||!augmented(key(b,j)))throw Error("not a square");
        count.squares++;
      }else{
        if(!Number.isInteger(outcome)||outcome<0||outcome>=idx||!c.rows[outcome].chords.every(augmented))throw Error("previous diagram missing an edge");
        count.earlier++;
      }
    }
  }
  return count;
}

for (const [order, marked] of [...Array(8).keys()].map(v => [8,v]).concat([[9,9]])) {
  const certificate = squareSmallCase(order, marked);
  const report = auditSquareCase(certificate);
  const sha256 = createHash("sha256").update(JSON.stringify(certificate)).digest("hex");
  console.log(JSON.stringify({...report, sha256}));
}
