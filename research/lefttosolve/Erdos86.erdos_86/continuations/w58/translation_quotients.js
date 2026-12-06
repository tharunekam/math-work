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
console.log(JSON.stringify({squareFreeQuotientTables:bounds,cubeReplay:cubes},null,2));
