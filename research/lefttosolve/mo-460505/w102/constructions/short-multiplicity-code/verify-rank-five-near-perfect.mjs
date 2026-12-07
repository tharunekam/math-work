// Run with node verify-rank-five-near-perfect.mjs. All coordinates use F3.
const points = [], index = new Map();
function encode(vector) {
  return vector.reduceRight((value, entry) => 3 * value + entry, 0);
}
for (let id = 1; id < 243; id++) {
  let rest = id;
  const v = [];
  for (let k = 0; k < 5; k++) {
    v.push(rest % 3);
    rest = Math.floor(rest / 3);
  }
  if (v.find(x => x !== 0) !== 1) continue;
  index.set(encode(v), points.length);
  index.set(encode(v.map(x => (3 - x) % 3)), points.length);
  points.push(v);
}
const lines = points.map((v, i) => points.map((w, j) => i === j ? [] :
  [1, 2].map(t => index.get(encode(v.map((x, k) => (x + t*w[k]) % 3))))));
const planes = points.map(v => points.map(w => v.reduce((s,x,j) => s+x*w[j],0) % 3 === 0));
const basis = points.flatMap((v,i) => v.reduce((s,x) => s+x,0) === 1 ? [i] : []);
const extras = points.flatMap((v,i) => v.filter(x => x !== 0).length >= 4 ? [i] : []);
function permutations(xs) {
  return !xs.length ? [[]] : xs.flatMap((x,i) =>
    permutations(xs.filter((_,j) => i !== j)).map(ys => [x,...ys]));
}
const monomial = [];
for (const perm of permutations([0,1,2,3,4])) for (let mask=0; mask<16; mask++) {
  const action = new Map();
  for (const i of extras) {
    const image = perm.map((j,k) => points[i][j] *
      (k > 0 && (mask & (1 << (k-1))) ? 2 : 1) % 3);
    action.set(i,index.get(encode(image)));
  }
  monomial.push(action);
}
function independentFours(cap) {
  const used = new Set(cap);
  for (let i=0; i<cap.length; i++) for (let j=0; j<i; j++) {
    for (const x of lines[cap[i]][cap[j]]) {
      if (used.has(x)) return false;
      used.add(x);
    }
  }
  return true;
}
const seeds = [], visited = new Set();
for (let j=0; j<extras.length; j++) for (let i=0; i<j; i++) {
  const a=extras[i], b=extras[j];
  if (visited.has(121*a+b) || !independentFours([...basis,a,b])) continue;
  const orbit = new Set();
  for (const action of monomial) {
    const u=action.get(a), v=action.get(b);
    orbit.add(121*Math.min(u,v) + Math.max(u,v));
  }
  for (const key of orbit) visited.add(key);
  seeds.push({pair:[a,b], orbit:orbit.size});
}
function choose(n,k) {
  let value=1;
  for (let i=1; i<=k; i++) value=value*(n-i+1)/i;
  return value;
}
function momentBounds(n) {
  const moment=[121,40*n,13*choose(n,2),4*choose(n,3)];
  const P=x=>(x-2)*(x-5)*(x-6);
  const coefficients=[P(0),P(1)-P(0),P(2)-2*P(1)+P(0),P(3)-3*P(2)+3*P(1)-P(0)];
  const budget=coefficients.reduce((s,v,j)=>s+v*moment[j],0);
  if (P(10)<=budget) throw Error("unsupported section size");
  const rare=[3,4,7,8,9], counts=Array(10).fill(0), quadrangles=[];
  function visit(i,left) {
    if (i<rare.length) {
      const k=rare[i];
      for (let c=0;c*P(k)<=left;c++) {
        counts[k]=c;
        visit(i+1,left-c*P(k));
      }
      return;
    }
    if (left) return;
    const remaining=121-rare.reduce((s,k)=>s+counts[k],0);
    const first=40*n-rare.reduce((s,k)=>s+k*counts[k],0);
    for (counts[2]=0; counts[2]<=remaining; counts[2]++) {
      counts[6]=first-5*remaining+3*counts[2];
      counts[5]=remaining-counts[2]-counts[6];
      if (counts[5]<0 || counts[6]<0) continue;
      const m=k=>counts.reduce((s,c,j)=>s+c*choose(j,k),0);
      if (m(2)!==moment[2] || m(3)!==moment[3]) continue;
      const q=(m(4)-choose(n,4))/3;
      if (Number.isInteger(q) && q>=0) quadrangles.push(q);
    }
  }
  visit(0,budget);
  return {budget, spectra:quadrangles.length, min:Math.min(...quadrangles), max:Math.max(...quadrangles)};
}
function coveringBound(v,k,t) {
  return t===0 ? 1 : Math.ceil(v*coveringBound(v-1,k-1,t-1)/k);
}
function extensions(seed,size,limit) {
  const cap=[...basis,...seed], member=new Uint8Array(121), multiplicity=new Uint8Array(121);
  for (const p of cap) member[p]=1;
  for (let i=0;i<cap.length;i++) for (let j=0;j<i;j++)
    for (const x of lines[cap[i]][cap[j]]) multiplicity[x]++;
  const available=points.flatMap((_,i)=>member[i]||multiplicity[i]?[]:[i]);
  let completed=0, doubleBlocking=0, saturating=0;
  function search(start,q) {
    if (cap.length===size) {
      completed++;
      if (planes.every(H=>cap.reduce((sum,i)=>sum+Number(H[i]),0)>=2)) doubleBlocking++;
      if (member.every((x,i)=>x||multiplicity[i])) saturating++;
      return;
    }
    for (let j=start; j<=available.length-(size-cap.length); j++) {
      const p=available[j];
      if (multiplicity[p]) continue;
      let intersections=0;
      for (const old of cap) {
        const [x,y]=lines[p][old];
        intersections+=multiplicity[x]+multiplicity[y];
      }
      if (intersections%3) throw Error("bad opposite-pair count");
      const next=q+intersections/3;
      if (next>limit) continue;
      for (const old of cap) for (const x of lines[old][p]) multiplicity[x]++;
      member[p]=1;
      cap.push(p);
      search(j+1,next);
      cap.pop();
      member[p]=0;
      for (const old of cap) for (const x of lines[old][p]) multiplicity[x]--;
    }
  }
  search(0,0);
  return {completed,doubleBlocking,saturating};
}
if (seeds.length!==2 || seeds[0].orbit!==480 || seeds[1].orbit!==240) throw Error("seed orbits");
for (const size of [12,13]) {
  const moments=momentBounds(size), covering=coveringBound(size,size-4,size-7);
  if (moments.max>=covering) throw Error("no seven-column normalization");
  const branches=seeds.map(s=>({...s,...extensions(s.pair,size,moments.max)}));
  if (branches.some(b=>b.doubleBlocking||b.saturating||b.completed!==(size===12?0:24056))) throw Error("unexpected census");
  console.log(JSON.stringify({size,moments,covering,branches}));
}
