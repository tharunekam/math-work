function fieldTables(degree) {
  const size = 2 ** degree;
  for (let low = 3; low < size; low += 2) {
    const poly = size + low, values = [];
    let x = 1;
    do {
      values.push(x);
      x <<= 1;
      if (x & size) x ^= poly;
    } while (x !== 1);
    if (values.length === size - 1) return [values, new Map(values.map((v,i) => [v,i]))];
  }
  throw Error('No primitive polynomial');
}

function gcd(a,b) { return b ? gcd(b,a%b) : a; }
function inverse(a,m) {
  let [oldR,r,oldT,t] = [m,a,0,1];
  while(r) {
    const q=Math.floor(oldR/r);
    [oldR,r]=[r,oldR-q*r]; [oldT,t]=[t,oldT-q*t];
  }
  return (oldT%m+m)%m;
}
function graph(n, rows) {
  const parent = new Map(), children = new Map(), cycle = new Set();
  for (const [c,a,b] of rows) {
    if (a===b || parent.has(a) || parent.has(b) || children.has(c)) throw Error('matching');
    parent.set(a,c); parent.set(b,c); children.set(c,[a,b]);
  }
  for (let v=0;v<n;v++) {
    const path = [], position = new Map(); let x=v;
    while (parent.has(x) && !position.has(x)) {
      position.set(x,path.length); path.push(x); x=parent.get(x);
    }
    if (position.has(x)) for (const y of path.slice(position.get(x))) cycle.add(y);
  }
  function depth(v) {
    let d=0;
    while (parent.has(v) && !cycle.has(v)) { d++; v=parent.get(v); }
    return d;
  }
  return {parent,children,cycle,depth};
}
function lift(row, initial, mod, period) {
  const n=row.length, initialGraph=graph(n,initial);
  let records=initial;
  if (period) {
    const bins = Array(period).fill(0);
    for (const [c] of initial) { const d=initialGraph.depth(c); if(d) bins[d%period]++; }
    const choice = bins.indexOf(Math.min(...bins));
    records=initial.filter(([c]) => !initialGraph.depth(c) || initialGraph.depth(c)%period!==choice);
  }
  const {parent,children,cycle}=graph(n,records), out=Array(n), sizes=new Map();
  const residue = x => (x%mod+mod)%mod;
  function size(x) {
    if (!sizes.has(x)) {
      const branch=(children.get(x)||[]).filter(y => !cycle.has(y));
      sizes.set(x,1+branch.reduce((a,y) => a+size(y),0));
    }
    return sizes.get(x);
  }
  function descend(c,anchor) {
    const ch=children.get(c);
    if(!ch) return;
    let [a,b]=ch;
    if(size(a)<size(b)) [a,b]=[b,a];
    out[a]=anchor+residue(row[a]-anchor);
    out[b]=2*out[c]-1-out[a];
    descend(a,anchor); descend(b,out[b]);
  }
  for(const c of cycle) out[c]=row[c];
  for(const c of cycle) {
    const ch=children.get(c), a=ch.find(v => cycle.has(v)), b=ch.find(v => !cycle.has(v));
    out[b]=2*out[c]-1-out[a]; descend(b,out[b]);
  }
  for(let c=0;c<n;c++) if (!parent.has(c)) { out[c]=row[c]; descend(c,out[c]); }
  if (out.some((z,i) => !Number.isInteger(z) || residue(z)!==row[i])) throw Error('lift residue');
  for(const [c,a,b] of records) if (2*out[c]-out[a]-out[b]!==1) throw Error('row');
  const t = 1 - Math.min(...out), actual=out.map(x=>x+t), sums=new Set(), triples=new Set();
  for(let i=0;i<n;i++) for(let j=i;j<n;j++) {
    sums.add(actual[i]+actual[j]);
    for(let k=j;k<n;k++) triples.add(actual[i]+actual[j]+actual[k]);
  }
  if(triples.size!==n*(n+1)*(n+2)/6) throw Error('B3');
  const overlap=[...sums].filter(x=>sums.has(x-1)).length, width=Math.max(...actual)-1;
  if (overlap<records.length || overlap>n/2-1) throw Error('unit count');
  if (!period && overlap!==n/2-1) throw Error('full attainment');
  return [records.length,overlap,width];
}
function verify(s) {
  const q=2**s, mod=q**3-1, [exp,log]=fieldTables(3*s);
  const base=[0,...Array.from({length:q-1},(_,i)=>exp[i*mod/(q-1)])];
  let k=1;
  while(k<mod && (gcd(k,mod)!==1 || (exp[k]^exp[k*q%mod]^exp[k*q*q%mod])!==1)) k++;
  if (k===mod) throw Error('primitive trace');
  const theta=exp[k]^1, inv=inverse(mod-k,mod);
  const row=base.map(v=>log.get(theta^v)*inv%mod);
  const sites=new Map();
  for(let a=0;a<q;a++) for(let b=a;b<q;b++) sites.set((row[a]+row[b])%mod,[a,b]);
  const initial=[];
  for(let c=0;c<q;c++) {
    const pair=sites.get((2*row[c]-1+mod)%mod);
    if(pair && pair[0]!==pair[1]) initial.push([c,...pair]);
  }
  if(initial.length!==q/2-1) throw Error('modular readout');
  return [q,lift(row,initial,mod,0),lift(row,initial,mod,2),lift(row,initial,mod,4)];
}
const results=[];
for(let s=1;s<=6;s++) results.push(verify(s));
console.log("q, full lift, period-2 lift, period-4 lift; each gives retained rows, actual overlaps, diameter");
for(const result of results) console.log(JSON.stringify(result));
