import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createHash } from 'node:crypto';
import { gunzipSync, gzipSync } from 'node:zlib';

function geometry(n) {
  const mod = x => (x % n + n) % n;
  const weight = (a,b,c,d) => (((a*n+b)*n+c)*n+d);
  const matrices = [], ids = new Map(), tags = [[],[],[],[]], symmetries = [];
  for (let a=0; a<n; a++) for (let c=0; c<n; c++) {
    for (let b=0; b<n; b++) for (let d=0; d<n; d++) {
      if (mod(a*d-b*c)!==1) continue;
      const z=matrices.length, t=mod(a+d), y=mod(b-c);
      const parity=n%2===0 ? (c%2 ? (1+a+d)%2 : b%2) : 0;
      ids.set(weight(a,b,c,d),z);
      matrices.push([a,b,c,d]);
      [[a,c],[b,d],[t,c],[t,y]].forEach(([v,w],j) => tags[j].push((parity*n+v)*n+w));
    }
  }
  const id = (a,b,c,d) => ids.get(weight(mod(a),mod(b),mod(c),mod(d)));
  const right = [], left = [];
  for (const [a,b,c,d] of matrices) {
    const orbit = new Set();
    const signs = c===0 && (a===1 || a===n-1) ? [1] : [1,-1];
    for (const k of signs) {
      orbit.add(id(k*a,k*b,k*c,k*d));
      orbit.add(id(k*d,-k*b,-k*c,k*a));
      orbit.add(id(k*a,-k*b,-k*c,k*d));
      orbit.add(id(k*d,k*b,k*c,k*a));
    }
    assert.ok(!orbit.has(undefined));
    symmetries.push([...orbit]);
    right.push([id(a,b+a,c,d+c),id(a,b-a,c,d-c),id(b,-a,d,-c),id(-b,a,-d,c)]);
    left.push([id(a+c,b+d,c,d),id(a-c,b-d,c,d),id(-c,-d,a,b),id(c,d,-a,-b)]);
  }
  return {n,N:matrices.length,classes:n*n*(n%2===0?2:1),tags,symmetries,right,left,identity:id(1,0,0,1)};
}

function maximumFlow(graph,source,sink) {
  const size=graph.length,dist=new Int32Array(size),next=new Int32Array(size),queue=new Int32Array(size);
  let value=0;
  for (;;) {
    dist.fill(-1); dist[source]=0; queue[0]=source;
    let end=1;
    for(let i=0; i<end; i++) {
      const v=queue[i];
      for(const edge of graph[v]) if(edge.cap && dist[edge.to]<0) {
        dist[edge.to]=dist[v]+1; queue[end++]=edge.to;
      }
    }
    if(dist[sink]<0) return value;
    next.fill(0);
    function augment(v,budget) {
      if(v===sink) return budget;
      for(;next[v]<graph[v].length;next[v]++) {
        const edge=graph[v][next[v]];
        if(!edge.cap || dist[edge.to]!==dist[v]+1) continue;
        const sent=augment(edge.to,Math.min(budget,edge.cap));
        if(sent) {edge.cap-=sent; graph[edge.to][edge.rev].cap+=sent; return sent;}
      }
      return 0;
    }
    for(let sent;(sent=augment(source,Number.MAX_SAFE_INTEGER));) value+=sent;
  }
}

function components(arcs) {
  const rev=arcs.map(()=>[]), seen=new Uint8Array(arcs.length), part=new Int32Array(arcs.length);
  arcs.forEach((out,v)=>out.forEach(w=>rev[w].push(v)));
  const order=[];
  function visit(v) {
    seen[v]=1;
    for(const w of arcs[v]) if(!seen[w]) visit(w);
    order.push(v);
  }
  for(let v=0;v<arcs.length;v++) if(!seen[v]) visit(v);
  part.fill(-1);
  function label(v,k) {
    part[v]=k;
    for(const w of rev[v]) if(part[w]<0) label(w,k);
  }
  let k=0;
  for(let i=order.length-1;i>=0;i--) if(part[order[i]]<0) label(order[i],k++);
  return part;
}

function reconstruct(G,degrees) {
  const {N,classes,tags,symmetries}=G, known=new Int8Array(N).fill(-1);
  const members=tags.map(feature=>{
    const buckets=Array.from({length:classes},()=>[]);
    feature.forEach((k,z)=>buckets[k].push(z));
    return buckets;
  });
  let forced=0,flows=0;
  function fix(z,value) {
    for(const w of symmetries[z]) {
      if(known[w]===-1) {known[w]=value; forced++;}
      else assert.equal(known[w],value);
    }
  }
  function residual(j) {
    const degree=Int32Array.from(degrees[j]);
    for(let z=0;z<N;z++) if(known[z]===1) degree[tags[j][z]]--;
    return degree;
  }
  function forcePair(i,j) {
    const A=tags[i],B=tags[j],source=2*classes,sink=source+1;
    const graph=Array.from({length:sink+1},()=>[]), links=[];
    function add(u,v,cap) {
      const forward={to:v,rev:graph[v].length,cap};
      graph[u].push(forward); graph[v].push({to:u,rev:graph[u].length-1,cap:0});
      return forward;
    }
    const a=residual(i),b=residual(j);
    for(let t=0;t<classes;t++) {
      assert.ok(a[t]>=0 && b[t]>=0);
      if(a[t]) add(source,t,a[t]);
      if(b[t]) add(classes+t,sink,b[t]);
    }
    for(let z=0;z<N;z++) if(known[z]<0) links.push([z,add(A[z],classes+B[z],1)]);
    assert.equal(maximumFlow(graph,source,sink),a.reduce((x,y)=>x+y,0));
    assert.equal(a.reduce((x,y)=>x+y,0),b.reduce((x,y)=>x+y,0)); flows++;
    const arcs=Array.from({length:source},()=>[]);
    for(const [z,e] of links) {
      const u=A[z],v=classes+B[z];
      if(e.cap===0) arcs[v].push(u); else arcs[u].push(v);
    }
    const parts=components(arcs);
    for(const [z,e] of links) if(parts[A[z]]!==parts[classes+B[z]]) fix(z,1-e.cap);
  }
  for(;;) {
    const previous=forced;
    for(let j=0;j<4;j++) {
      // Occupied and unknown counts must describe the same instant. Gather all
      // implied labels before propagating any of their symmetry orbits.
      const a=residual(j),pending=[];
      members[j].forEach((bucket,t)=>{
        const unknown=bucket.filter(z=>known[z]<0);
        assert.ok(a[t]>=0 && a[t]<=unknown.length);
        if(a[t]===0 || a[t]===unknown.length)
          for(const z of unknown) pending.push([z,Number(a[t]!==0)]);
      });
      for(const [z,v] of pending) fix(z,v);
    }
    if(forced===N) break;
    for(let i=0;i<4;i++) for(let j=i+1;j<4 && forced<N;j++) forcePair(i,j);
    if(forced===previous || forced===N) break;
  }
  return {known,forced,flows};
}

function fixture(G) {
  const dist=new Int16Array(G.N).fill(-1),queue=[G.identity];
  dist[G.identity]=0;
  for(let i=0;i<queue.length;i++) for(const w of G.right[queue[i]]) if(dist[w]<0) {
    dist[w]=dist[queue[i]]+1; queue.push(w);
  }
  assert.equal(queue.length,G.N);
  const D=dist.reduce((a,b)=>Math.max(a,b),0);
  const cuts=[];
  for(let r=0;r<D;r++) {
    const data=Array.from({length:4},()=>Array(G.classes).fill(0));
    for(let z=0;z<G.N;z++) if(dist[z]<=r) G.tags.forEach((tag,i)=>data[i][tag[z]]++);
    cuts.push(data);
  }
  return {n:G.n,kind:'four-projected-ball-marginals',cuts};
}

if(process.argv[2]==='--emit') {
  const n=Number(process.argv[3]); assert.ok(Number.isInteger(n)&&n>=3&&n<=20);
  const raw=Buffer.from(JSON.stringify(fixture(geometry(n))));
  console.log(JSON.stringify({encoding:'gzip-base64',sha256:createHash('sha256').update(raw).digest('hex'),
    bytes:raw.length,data:gzipSync(raw,{level:9}).toString('base64')}));
} else {
  const packet=JSON.parse(fs.readFileSync(process.argv[2]??new URL('trace-marginals-at-14.json',import.meta.url),'utf8'));
  const raw=gunzipSync(Buffer.from(packet.data,'base64'));
  assert.equal(createHash('sha256').update(raw).digest('hex'),packet.sha256); assert.equal(raw.length,packet.bytes);
  const data=JSON.parse(raw);assert.equal(data.kind,'four-projected-ball-marginals');
  const G=geometry(data.n),results=[];
  for(let r=0;r<data.cuts.length;r++) {
    const q=reconstruct(G,data.cuts[r]),exterior=new Set();
    for(let z=0;z<G.N;z++) if(q.known[z]===1) {
      for(const w of [...G.left[z],...G.right[z]]) if(q.known[w]===0) exterior.add(w);
    }
    results.push({r,forced:q.forced,flows:q.flows,certainNext:exterior.size});
  }
  console.log(JSON.stringify({n:data.n,population:G.N,results},null,2));
}
