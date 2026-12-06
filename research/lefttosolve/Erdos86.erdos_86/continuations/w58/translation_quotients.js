"use strict";

function check(condition, message) {
  if (!condition) throw Error(message);
}

function xorSquareCatalog(r) {
  const q = 1 << r, faces = new Set();
  for (let d = 1; d < q; ++d)
    for (let x = 0; x < q; ++x)
      for (let y = 0; y < q; ++y) {
        const cells = [x*q+y, (x^d)*q+y, x*q+(y^d), (x^d)*q+(y^d)];
        faces.add(cells.reduce((mask, p) => mask | (1 << p), 0));
      }
  return Array.from(faces);
}
function count(x) {
  let n = 0;
  for (; x; x &= x-1) n++;
  return n;
}
function parity(x) { return count(x) & 1; }
function tableExtremum(r) {
  const q = 1 << r, faces = xorSquareCatalog(r);
  let max = 0, first = 0, maximizers = 0;
  for (let m = 0; m < 2 ** (q*q); ++m) {
    if (faces.some(f => (f & m) === f)) continue;
    const z = count(m);
    if (z > max) { max=z; first=m; maximizers=0; }
    if (z === max) maximizers++;
  }
  return {r, cells:q*q, squares:faces.length, maximum:max,
          firstWitness:first.toString(16), maximizers};
}
function host(n) {
  const N = 1 << n, E = [], edgeOf = new Map();
  for (let i=0; i<n; ++i)
    for (let v=0; v<N; ++v) if ((v & (1<<i)) === 0) {
      const x = parity(v) ? v^(1<<i) : v;
      E.push([i,x,x^(1<<i)]);
      edgeOf.set(i*N+v, E.length-1);
    }
  const index=(i,v) => edgeOf.get(i*N+(v & ~(1<<i)));
  const F=[];
  for(let i=0;i<n;++i) for(let j=0;j<i;++j)
    for(let v=0;v<N;++v) if ((v & ((1<<i)|(1<<j)))===0)
      F.push([index(i,v),index(j,v),index(i,v^(1<<j)),index(j,v^(1<<i))]);
  return {N,E,F,index};
}
function subspaces(n) {
  const ev=Array.from({length:1<<n},(_,x)=>x).filter(x=>!parity(x));
  const keys=new Set(["0"]), spaces=[[0]];
  for(let k=0;k<spaces.length;++k) for(const v of ev) {
    const K=spaces[k]; if(K.includes(v)) continue;
    const L=K.concat(K.map(x=>x^v)).sort((a,b)=>a-b), key=L.join(",");
    if(!keys.has(key)){ keys.add(key); spaces.push(L); }
  }
  return spaces;
}
function quotient(n,K,H) {
  const rep=x=>Math.min(...K.map(k=>x^k));
  const representative=Array.from(new Set(Array.from({length:H.N}, (_,x)=>x)
    .filter(x=>!parity(x)).map(rep))).sort((a,b)=>a-b);
  const q=representative.length;
  const basis=[];
  let span=[0];
  for(const x of representative) if(!span.includes(x)) {
    basis.push(x); span=span.concat(span.map(s=>rep(s^x)));
  }
  const code=new Map(span.map((v,i)=>[v,i]));
  const proj=x=>code.get(rep(x^(parity(x)?1:0)));
  const labels=Array.from({length:q},()=>[]);
  for(let i=0;i<n;++i) labels[proj(1<<i)].push(i);
  const orb=Array.from({length:n*q},()=>[]);
  for(let t=0;t<H.E.length;++t){const [i,x]=H.E[t];orb[i*q+proj(x)].push(t);}
  return {q,labels,orb,proj};
}
function sampleCheck(n,K,H,mask,bounds,acc) {
  const {q,labels,orb,proj}=quotient(n,K,H);
  const z=K.length, sums=orb.map(O=>O.reduce((a,e)=>a+((mask>>>e)&1),0));
  const dense=sums.map(b=>4*b>3*z);
  const lifted=H.E.map(([i,x])=>dense[i*q+proj(x)]);
  check(!H.F.some(f=>f.every(e=>lifted[e])),"dense-orbit graph has full square");
  let retained=0,lost=0,disagreements=0;
  for(let v=0;v<sums.length;++v){
    retained+=sums[v]; if(!dense[v]) lost+=sums[v];
    disagreements+=2*sums[v]*(z-sums[v]);
  }
  check(lost*z<=2*disagreements,"threshold disagreement charge");
  const occ=Array.from({length:q},()=>Array(q).fill(-1)), s=Array(q).fill(0);
  for(let t=0;t<H.E.length;++t) if(lifted[t]){
    const [i,x,y]=H.E[t], a=proj(x), b=proj(y);
    check(occ[a][b]<0||occ[a][b]===i,"repeated displacement at a cell");
    occ[a][b]=i;
  }
  for(let x=0;x<q;++x)for(let y=0;y<q;++y)
    if(occ[x][y]>=0)s[x^y]++;
  const total=s.reduce((a,b)=>a+b,0);
  const max=bounds[Math.log2(q)].maximum;
  check(total*total<=max*labels.reduce((a,l,c)=>a+l.length*s[c],0),
        "weighted quotient square bound");
  const choice=Array(q).fill(-1); let samples=0,sumSizes=0;
  function select(a){
    if(a<q){for(const i of labels[a].length?labels[a]:[-1]){choice[a]=i;select(a+1);}return;}
    let table=0;
    for(let x=0;x<q;++x)for(let y=0;y<q;++y)
      if(occ[x][y]>=0&&occ[x][y]===choice[x^y]) table|=1<<(x*q+y);
    check(!xorSquareCatalog(Math.log2(q)).some(f=>(table&f)===f),"quotient square");
    samples++; sumSizes+=count(table);
  }
  select(0);
  check(sumSizes===s.reduce((a,b,c)=>a+(b?samples/labels[c].length*b:0),0),
        "representative mean mismatch");
  const invariant=sums.every(b=>b===0||b===z);
  if(invariant)check(retained===z*total,"invariant edge readback");
  acc.groups++; acc.invariant+=invariant?1:0; acc.selections+=samples;
}
const bounds=[0,1,2].map(tableExtremum), cubes=[];
for(let n=1;n<=3;++n){
  const H=host(n), sub=subspaces(n), a={n,subspaces:sub.length,squareFree:0,groups:0,invariant:0,selections:0};
  for(let m=0;m<2**H.E.length;m++) {
    if(H.F.some(f=>f.every(e=>((m>>>e)&1)!==0))) continue;
    a.squareFree++;
    for(const K of sub)sampleCheck(n,K,H,m,bounds,a);
  }
  cubes.push(a);
}
function replayAffinePlanes() {

function must(value, label) { if (!value) throw Error(label); }
function parity(x) { let v=0; for (;x;x&=x-1) v^=1; return v; }
function weight(x) { let v=0; for (;x;x&=x-1) v++; return v; }
function syndrome(x) { let s=0; for(let i=0;x;++i,x>>>=1) if(x&1)s^=i; return s; }
function hadamard(a) {
  const z=a.slice();
  for(let d=1;d<z.length;d*=2)
    for(let i=0;i<z.length;i+=2*d)
      for(let j=0;j<d;++j) {
        const x=z[i+j],y=z[i+j+d]; z[i+j]=x+y;z[i+j+d]=x-y;
      }
  return z;
}
function planes(m) {
  const p=new Set();
  for(let a=0;a<m;++a)for(let b=0;b<m;++b)for(let c=0;c<m;++c)
    if(a!==b&&a!==c&&b!==c)p.add((1<<a)|(1<<b)|(1<<c)|(1<<(a^b^c)));
  return [...p];
}
function basis(r,avoid) {
  const m=2**r, shift=(m-1)^avoid, v=[];
  for(let x=1;x<m-1;++x) if(weight(x)>=2){
    const a=x&-x;
    v.push((1<<shift)|(1<<(a^shift))|(1<<((x^a)^shift))|(1<<(x^shift)));
  }
  return v;
}
function linearSpan(v) {
  let s=[0]; for(const t of v) s=s.concat(s.map(x=>x^t));return s;
}
function coordinateProof(r) {
  const m=2**r,P=planes(m);
  for(let i=0;i<m;++i) {
    const b=basis(r,i), k=linearSpan(b);
    must(b.every(p=>P.includes(p)&&!(p&(1<<i))),"basis is a transverse plane");
    must(new Set(k).size===2**(m-r-2),"independent basis");
    must(k.every(z=>(z&(1<<i))===0&&parity(z)===0&&syndrome(z)===0),"syndrome kernel");
    let expected=0;
    for(let z=0;z<2**m;++z)if(!(z&(1<<i))&&!parity(z)&&!syndrome(z))expected++;
    must(k.length===expected,"basis spans full kernel");
  }
  return {axes:m,planes:P.length,transverseBasisSize:m-r-2};
}
const geom=[2,3,4].map(coordinateProof);
const bits=8,N=1<<bits,P=planes(bits),K=Array.from({length:N},(_,x)=>x)
  .filter(x=>!parity(x)&&!syndrome(x));
const Q=Array.from({length:bits},(_,i)=>K.filter(z=>!(z&(1<<i))));
const trans=Array.from({length:bits},(_,i)=>P.filter(p=>!(p&(1<<i))));
const bCount=trans[0].length, size=Q[0].length;
const haus=Array.from({length:N},(_,T)=>{
  const g=Array.from({length:bits},(_,i)=>(T&(1<<i))?-1:1);
  const a=hadamard(g),best=Math.max(...a.map(Math.abs)),distance=(bits-best)/2;
  let bad=0;
  for(let x=0;x<bits;++x)for(let b=0;b<bits;++b)for(let c=0;c<bits;++c)
    if(g[x]*g[x^b]*g[x^c]*g[x^b^c]<0)bad++;
  must(a.reduce((s,x)=>s+x**4,0)===bits**4-2*bits*bad,"fourth moment");
  must(distance*bits**2<=bad&&bad<=4*distance*bits**2,"affine distance");
  return {distance,bad,trans:trans.map(planes=>planes.reduce((s,p)=>s+parity(p&T),0))};
});
let random=0x54e319c7;
function next(){random=(Math.imul(random,1664525)+1013904223)>>>0;return random;}
function empty(){return Array.from({length:bits},()=>new Uint8Array(N));}
function squareFree(f){
  for(let i=0;i<bits;++i)for(let x=0;x<N;++x) {
    if(f[i][x]!==f[i][x^(1<<i)])return false;
    for(let j=0;j<i;++j)if(f[i][x]&&f[j][x]&&f[i][x^(1<<j)]&&f[j][x^(1<<i)])return false;
  }
  return true;
}
function greedy() {
  const f=empty(), edges=[];
  for(let i=0;i<bits;++i)for(let x=0;x<N;++x)if(!(x&(1<<i)))edges.push([i,x]);
  for(let j=edges.length-1;j>0;--j){const k=next()%(j+1);[edges[j],edges[k]]=[edges[k],edges[j]];}
  for(const [i,x] of edges){
    let bad=false;
    for(let j=0;j<bits&&!bad;++j)if(j!==i)
      bad=!!(f[j][x]&&f[j][x^(1<<i)]&&f[i][x^(1<<j)]);
    if(!bad)f[i][x]=f[i][x^(1<<i)]=1;
  }
  return f;
}
function checker(full,phase){
  const f=empty();
  for(let i=0;i<bits;++i)for(let x=0;x<N;++x)
    f[i][x]=(i===full)?1:(parity(x&~(1<<i))^((phase>>i)&1));
  return f;
}
let cases=0,nonemptyCores=0,zeroTransverseTests=0,rowTests=0;
function verify(f) {
  must(squareFree(f),"input");
  const c=empty();let kept=0,core=0,kdiff=0,pdiff=0,through=0,coset=0;
  for(let i=0;i<bits;++i) {
    const row=Array.from(f[i]), hat=hadamard(row.map(b=>2*b-1));
    let badPlanes=0;
    for(let x=0;x<N;++x) {
      kept+=row[x];
      const r=Q[i].reduce((s,z)=>s+row[x^z],0);
      for(const z of Q[i])kdiff+=row[x]^row[x^z];
      for(const z of K)if(z&(1<<i))coset+=row[x]^row[x^z];
      for(const p of P)if(p&(1<<i))through+=row[x]^row[x^p];
      const z1=K.find(z=>(z&(1<<i))!==0);
      const t=Q[i].reduce((s,z)=>s+row[x^z1^z],0);
      if(4*Math.min(r,t)>3*size){c[i][x]=1;core++;}
      for(const p of trans[i])badPlanes+=row[x]^row[x^p];
    }
    must(badPlanes*N===hat.reduce((a,h,t)=>a+h*h*haus[t].trans[i],0),"spectral mask readback");
    pdiff+=badPlanes;rowTests++;
  }
  must(squareFree(c),"square in invariant core");
  must(2*kept*size<=(bits*N+core)*size+4*kdiff,"two-half core budget");
  must(2*bCount*kdiff<=size*(bits-3-2)*pdiff,"averaged transverse basis");
  must(2*kept*bCount<=(bits*N+core)*bCount+2*(bits-3-2)*pdiff,"combined local test");
  const throughCount=P.length-bCount;
  must(2*kept*size-coset<=2*core*size+8*kdiff,"opposite-half overlap");
  must(Math.abs(coset*throughCount-through*size)<=kdiff*throughCount,"through-plane transport");
  must(through<=2*kept*throughCount,"two-event overlap nonnegative");
  must(4*bCount*(2*kept*throughCount-through)<=
       8*bCount*throughCount*core+18*(bits-3-2)*throughCount*pdiff,
       "marked-plane overlap bound");
  if(core)nonemptyCores++; if(!pdiff)zeroTransverseTests++; cases++;
}
verify(empty());for(let phase=0;phase<256;phase++)verify(checker(phase%9-1,phase));
for(let t=0;t<120;++t)verify(greedy());
return {geometry:geom,affineTruthTables:haus.length,graphs:cases,rowSpectralReadbacks:rowTests,nonemptyCores,zeroTransverseTests};
}
console.log(JSON.stringify({squareFreeQuotientTables:bounds,cubeReplay:cubes,affinePlaneReplay:replayAffinePlanes()},null,2));
