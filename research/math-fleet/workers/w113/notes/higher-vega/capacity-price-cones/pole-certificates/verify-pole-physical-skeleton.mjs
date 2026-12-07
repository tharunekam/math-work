import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const reduced=JSON.parse(fs.readFileSync(path.join(dir,'pole-physical-skeleton-input.json'),'utf8'));
function assert(q,why){
  if(!q)throw Error(why);
}
// Construct the published site order: Wagner core 0–7, hexagon 8–13, poles 14 and 15.
function physicalAdj(){
  function edge(i,j){
    if(i>j)return edge(j,i);
    if(i===j)return false;
    if(j<8)return j-i>=3&&j-i<=5;
    if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);
    if(j<14)return j-i===1||j-i===5;
    return i<14?(i-8)%2===j-14:i===14&&j===15;
  }
  return Array.from({
    length:16
  },(_,i)=>Array.from({
    length:16
  },(_,j)=>j).reduce((s,j)=>s|(+edge(i,j)<<j),0));
}
// Rebuild all independent-set, price-signature and unsuccessful cheap-fill guards.
function blocks(p,adj){
  const n=p.sites.length,U=(1<<n)-1,b=x=>31-Math.clz32(x&-x),nb=p.sites.map(i=>p.sites.reduce((a,j,k)=>a|((adj[i]>>j&1)<<k),0)),ind=new Uint8Array(U+1),inds=[];
  ind[0]=1;
  for(let i=1;i<=U;i++)if(ind[i&(i-1)]&&!(nb[b(i)]&i)){
    ind[i]=1;
    inds.push(i)
  }
  const max=inds.filter(I=>p.sites.every((_,j)=>(I>>j&1)||(nb[j]&I))),Z=Array(n).fill(0),v=(f)=>Z.map((_,j)=>f(j)),w=(I,j)=>(I>>j)&1,base=Z.map((_,j)=>v(i=>+(i===j))).concat(max.map(I=>v(i=>2-5*w(I,i))));
  const owner=I=>max.filter(j=>j!==I).map(J=>v(k=>w(I,k)-w(J,k)));
  function choices(I,h,k){
    const map=new Map();
    for(let i=0;i<n;i++)if(!w(I,i)){
      let M=I&nb[i];
      map.set(M,(map.get(M)||0)|(1<<i))
    }
    return [...map].sort((a,b)=>b[1]-a[1]).map(([M,V])=>[V,v(i=>2*k*k*w(I,i)-100*h*h*w(M,i)-k*k+4*h*k),M]);
  }
  function fail(I,allow){
    return inds.filter(J=>!(J&~allow)&&p.sites.every((_,j)=>!w(allow,j)||w(J,j)||(nb[j]&J))).map(J=>v(i=>1-2*w(I|J,i)));
  }
  return {
    n,U,nb,inds,max,Z,base,owner,choices,fail
  };
}
function nonnegativeDependence(rows,terms,need){
  const sum=rows[0].map(()=>0n), seen=new Set();
  for(const [i,s] of terms){
    assert(Number.isInteger(i)&&i>=0&&i<rows.length&&!seen.has(i),'row index');
    seen.add(i);
    const c=BigInt(s);
    assert(c>0n,'nonpositive coefficient');
    rows[i].forEach((v,j)=>{
      sum[j]+=c*BigInt(v);
    });
  }
  assert(seen.size>0&&sum.every(x=>x===0n)&&(need===undefined||seen.has(need)),'Farkas identity');
}
// Each omitted guard has a replayed integer Farkas implication from the remaining guards.
function exactPhysical(u,p){
  const B=blocks({
    sites:Array.from({
      length:16
    },(_,i)=>i)
  },physicalAdj()),I=27136,unit=B.base.slice(0,16),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),norm=q=>{
    const g=q.reduce(gcd,0)||1;
    return q.map(v=>v/g);
  },seen=new Set(),start=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,r])=>r.map(x=>m&u?x:-x)),B.fail(I,u)).map(norm).filter(q=>{
    if(seen.has(q.join()))return false;seen.add(q.join());return true;
  });
  const keep=new Set(p.rows.map(r=>r.join())),groups=start.slice(16);
  assert(keep.size===p.rows.length&&p.rows.every(r=>groups.some(s=>s.join()===r.join())),'source rows');
  const removed=groups.filter(r=>!keep.has(r.join())),basis=p.rows.concat(unit);
  assert(p.dual.length===removed.length,'redundancy count');
  removed.forEach((r,i)=>nonnegativeDependence(basis.concat([r.map(v=>-v)]),p.dual[i],basis.length));
  return p.rows;
}
// Homogeneous double description starts with coordinate rays. A new ray is the intersection
// of a crossing two-dimensional face with the next rational hyperplane.
function vHull(rows,opts={
}){
  const n=rows[0].length,g=(a,b)=>{
    while(b)[a,b]=[b,a%b];
    return Math.abs(a)
  },dot=(r,w)=>r.reduce((t,v,j)=>t+v*w[j],0),ones=0xffffffff;
  const idx=Array.from({
    length:n
  },(_,j)=>j),mask=(1<<n)-1,bitcnt=a=>{
    a-=a>>>1&0x55555555;
    a=(a&0x33333333)+(a>>>2&0x33333333);
    return (a+(a>>>4)&0x0f0f0f0f)*0x01010101>>>24;
  };
  let V=idx.map(j=>({
    w:idx.map(i=>+(i===j)),lo:mask^(1<<j),hi:0
  })),pending=rows.map((r,j)=>({
    r,j
  })),hist=[];
  for(let step=0;pending.length;step++){
    let best=Infinity,m=-1,vals;
    for(let i=0;i<pending.length;i++){
      const h=pending[i],dv=V.map(v=>dot(h.r,v.w));
      let p=0,a=0;
      for(const v of dv){
        if(v>0)p++;
        else if(v<0)a++;
      }
      const rank=a===0?-10000:(p*a-a*3);
      if(rank<best){
        m=i;
        best=rank;
        vals=dv;
      }
    }
    const [{
      r,j
    }]=pending.splice(m,1),P=[],N=[],O=[],f=step+n,lo=f<32?1<<f:0,hi=f<32?0:1<<(f-32);
    for(let l=0;l<V.length;l++)if(vals[l]>0)P.push(l);
    else if(vals[l]<0)N.push(l);
    else O.push(l);
    if(P.length+N.length===0){
      continue;
    }
    const more=[],seen=new Set();
    for(const a of P){
      const A=V[a];
      for(const b of N){
        const B=V[b],l=A.lo&B.lo,h=A.hi&B.hi;
        if(bitcnt(l)+bitcnt(h)<n-2)continue;
        let adjacent=true;
        for(let k=0;k<V.length;k++)if(k!==a&&k!==b&&(V[k].lo&l)===l&&(V[k].hi&h)===h){
          adjacent=false;
          break;
        }
        if(!adjacent)continue;
        let w=A.w.map((x,i)=>-vals[b]*x+vals[a]*B.w[i]);
        if(!w.every(Number.isSafeInteger))throw Error('overflow');
        const d=w.reduce(g,0);
        w=w.map(x=>x/d);
        const key=w.join();
        if(seen.has(key))continue;
        seen.add(key);
        more.push({
          w,lo:l|lo,hi:h|hi
        });
      }
    }
    for(const i of O){
      V[i].lo|=lo;
      V[i].hi|=hi;
    }
    V=P.concat(O).map(i=>V[i]).concat(more);
    hist.push([j,V.length]);
    if(V.length>(opts.cap||30000))throw Error('v cap '+JSON.stringify(hist));
  }
  return {
    n,count:V.length,hist,V:V.map(v=>v.w)
  };
}
// Enumerate both exterior poles. Fill a subset of core sites completely and at most one
// additional site partially. Doubled selection weights keep the half constraint integral.
function poleWitness(w,adj){
  const n=w.length,W=w.reduce((s,x)=>s+x,0),wt=Array(256).fill(0),e=Array(256).fill(0),L=Array.from({
    length:8
  },()=>Array(256).fill(0));
  for(let S=1;S<256;S++){
    const bit=S&-S,j=31-Math.clz32(bit),T=S^bit;
    wt[S]=wt[T]+w[j];
    e[S]=e[T]+w[j]*L[j][T];
    for(let i=0;i<8;i++)L[i][S]=L[i][T]+((adj[i]>>j&1)?w[j]:0);
  }
  let best=Infinity,arg=null;
  for(const I of [27136,38144]){
    let A=0;
    const r=Array(8).fill(0),v=Array(256).fill(0);
    for(let k=8;k<16;k++)if(I>>k&1){
      A+=w[k];
      for(let i=0;i<8;i++)if(adj[i]>>k&1)r[i]+=w[k];
    }
    for(let S=0;S<256;S++){
      if(S){
        const bit=S&-S,j=31-Math.clz32(bit);
        v[S]=v[S^bit]+w[j]*r[j];
      }
      const m=W-2*(A+wt[S]);
      if(m<0)continue;
      const base=4*(e[S]+v[S]);
      if(base>=best)continue;
      if(m===0){
        best=base;
        arg=[I,S,-1,0];
        continue;
      }
      for(let j=0;j<8;j++)if(!(S>>j&1)&&2*w[j]>=m){
        const q=base+2*m*(r[j]+L[j][S]);
        if(q<best){
          best=q;
          arg=[I,S,j,m];
        }
      }
    }
  }
  if(!arg||!Number.isSafeInteger(best))throw Error('bad half');
  return {
    arg,best,W,pass:25*best<=2*W*W,gap:2*W*W-25*best
  };
}
// Independently re-evaluate the actual 16-vertex graph against the returned physical selection.
function witnessData(w,adj){
  const h=poleWitness(w,adj),[I,S,j,m]=h.arg,z=w.map((v,k)=>( (I|S)>>k&1)?2*v:k===j?m:0),az=z.map((_,i)=>z.reduce((s,v,k)=>s+((adj[i]>>k&1)?v:0),0));
  const E=z.reduce((s,x,i)=>s+x*az[i],0)/2;
  if(E!==h.best||z.reduce((s,x)=>s+x,0)!==h.W||z.some((v,i)=>v<0||v>2*w[i]))throw Error('source verification');
  return {
    w,z,az,W:h.W,D:h.gap,arg:h.arg
  };
}
// A binary quadratic A*s^2 + C*s*t + B*t^2 with A,B >= 0 is nonnegative for all
// nonnegative s,t precisely when C >= 0 or C^2 <= 4*A*B.
function segmentOK(a,b){
  const c=4*a.W*b.W-25*a.z.reduce((s,x,i)=>s+x*b.az[i],0);
  if(c>=0)return true;
  const l=4*a.D*b.D,r=c*c;
  if(Number.isSafeInteger(l)&&Number.isSafeInteger(r))return l>=r;
  return 4n*BigInt(a.D)*BigInt(b.D)>=BigInt(c)**2n;
}
// Two distinct rays are adjacent if their common vanishing rows define a face
// with just those two rays. At least n-2 such rows are necessary in an n-dimensional cone.
function edgesCone(V,rows){
  const n=V[0].length,units=Array.from({
    length:n
  },(_,j)=>Array.from({
    length:n
  },(_,i)=>+(i===j))),a=units.concat(rows),N=V.length,bit=a.map((_,j)=>1<<(j%32)),sets=a.map(()=>[]),lo=new Int32Array(N),hi=new Int32Array(N),low=Array.from({
    length:N
  },()=>[]),edges=[];
  const pc=a=>{
    a-=a>>>1&0x55555555;
    a=(a&0x33333333)+(a>>>2&0x33333333);
    return (a+(a>>>4)&0x0f0f0f0f)*0x01010101>>>24;
  };
  for(let k=0;k<N;k++)for(let i=0;i<a.length;i++){
    let v=0;
    for(let j=0;j<n;j++)v+=V[k][j]*a[i][j];
    if(v<0)throw Error('outside original');
    if(v===0){
      sets[i].push(k);
      low[k].push(i);
      if(i<32)lo[k]|=bit[i];
      else hi[k]|=bit[i];
    }
  }
  for(const p of low)p.sort((x,y)=>sets[x].length-sets[y].length);
  for(let i=0;i<N;i++)for(let j=0;j<i;j++){
    const x=lo[i]&lo[j],y=hi[i]&hi[j];
    if(pc(x)+pc(y)<n-2)continue;
    let t;
    for(const k of low[i])if(k<32?(x&bit[k]):(y&bit[k])){
      t=k;
      break;
    }
    if(t===undefined)throw Error('no facet');
    let adj=true;
    for(const k of sets[t])if(k!==i&&k!==j&&(lo[k]&x)===x&&(hi[k]&y)===y){
      adj=false;
      break;
    }
    if(adj)edges.push([j,i]);
  }
  return edges;
}
// Try interpolating witnesses first, then apply a common physical selector at both ends.
// If finer control is needed, split the span at its primitive integral ray a+b.
function flexibleEdges(V,edges,adj,cap=6){
  let exact=0,own=0,recovered=0;
  const H=V.map(w=>witnessData(w,adj)),g=(a,b)=>b?g(b,a%b):Math.abs(a),hist=Array(cap+1).fill(0),bad=[];
  const pool=new Map();
  function fixed(a,I,S,j){
    const w=a.w,N=a.W;
    let m=N;
    for(let i=0;i<16;i++)if((I|S)>>i&1)m-=2*w[i];
    if(m<0||(j<0?m!==0:m>2*w[j]))return null;
    const z=w.map((v,i)=>((I|S)>>i&1)?2*v:i===j?m:0),az=z.map((_,i)=>z.reduce((s,v,k)=>s+((adj[i]>>k&1)?v:0),0)),q=z.reduce((s,x,i)=>s+x*az[i],0)/2,D=2*N*N-25*q;
    if(D<0)return null;
    return {
      w,z,az,W:N,D,arg:[I,S,j,m]
    };
  }
  function apply(a,b){
    const [I,S,j]=a.arg,h=fixed(b,I,S,j);
    return h&&segmentOK(a,h);
  }
  function policies(a){
    const key=a.w.join();
    if(pool.has(key))return pool.get(key);
    const w=a.w,o=[],small=w.slice(0,8).reduce((s,x,i)=>s|((x>0)<<i),0);
    for(const I of [27136,38144])for(let S=0;S<256;S++){
      if(S&~small)continue;
      for(let j=-1;j<8;j++){
        if(j>=0&&(!(small>>j&1)||S>>j&1))continue;
        const z=fixed(a,I,S,j);
        if(z)o.push(z);
      }
    }
    if(pool.size<7000)pool.set(key,o);
    return o;
  }
  function other(a,b){
    for(const z of policies(a)){
      const [I,S,j]=z.arg;
      const h=fixed(b,I,S,j);
      if(h&&segmentOK(z,h))return true;
    }
    return false;
  }
  function rec(a,b,d){
    if(segmentOK(a,b)){
      hist[d]++;
      return true;
    }
    if(apply(a,b)||apply(b,a)||other(a,b)||other(b,a)){
      hist[d]++;
      recovered++;
      return true;
    }
    if(d>=cap)return false;
    let w=a.w.map((x,i)=>x+b.w[i]),k=w.reduce(g,0);
    w=w.map(v=>v/k);
    const h=witnessData(w,adj);
    if(h.D<0)return false;
    return rec(a,h,d+1)&&rec(h,b,d+1);
  }
  for(const [a,b]of edges){
    if(rec(H[a],H[b],0))exact++;
    else bad.push([a,b]);
  }
  return {
    accepted:exact,total:edges.length,recovered,hist,bad
  };
}
function replay(p){
  const rows=exactPhysical(p.u,p),h=vHull(rows,{
    cap:60000
  }),G=physicalAdj();
  let equal=0;
  for(const w of h.V){
    const t=witnessData(w,G);
    assert(t.D>=0,'vertex');
    if(t.D===0)equal++;
  }
  const E=edgesCone(h.V,rows),R=flexibleEdges(h.V,E,G,7);
  assert(R.bad.length===0,'unproved original edges '+JSON.stringify(R.bad.slice(0,3)));
  return {
    U:p.u,retained_rows:rows.length,rays:h.count,full_pole_equality_rays:equal,physical_edges:E.length,verified_edges:R.accepted,subsegments_by_depth:R.hist
  };
}
export { physicalAdj, exactPhysical, vHull, witnessData };
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(reduced.map(replay), null, 2));
}
