"use strict";

const fs = require("node:fs");
const path = require("node:path");
const file = name => JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));

function primeDivisors(value) {
  const factors = [];
  for (let q = 2; q*q <= value; q++) {
    if (value % q) continue;
    factors.push(q);
    while (value % q === 0) value /= q;
  }
  if (value > 1) factors.push(value);
  return factors;
}

function dimensions(row) {
  const {support, mode, prime, D, exact_period:period} = row;
  if (D !== support.reduce((a,b) => a*b, 1) || ![1,3].includes(mode) || period !== 2*mode*D) {
    throw Error("Inconsistent support or period");
  }
  if (primeDivisors(prime)[0] !== prime || 2*(prime-1)**2 > Number.MAX_SAFE_INTEGER) {
    throw Error("Modulus must be prime and its modular products must be exact");
  }
  return {support, mode, prime, D, period};
}

function fibonacciTable(D, prime) {
  const f = new Uint32Array(6*D+2);
  f[1] = 1;
  for (let n = 2; n < f.length; n++) f[n] = (f[n-1]+f[n-2]) % prime;
  return f;
}

function fastFib(n, prime) {
  if (n === 0) return [0,1];
  const [a,b] = fastFib(Math.floor(n/2), prime);
  const c = a*((2*b+prime-a)%prime)%prime;
  const d = (a*a+b*b)%prime;
  return n%2 ? [d,(c+d)%prime] : [c,d];
}


function fourAtFreeMask(row, mask, histograms, charts) {
  const {D,prime:p,support} = row;
  const comp = support.reduce((acc,q,i) => mask & (1<<i) ? acc : acc*q,1);
  const base = 1+Math.max(...row.phases.map(phase => Math.max(phase[6][1],phase[6][2])));
  if (base**4>Number.MAX_SAFE_INTEGER) throw Error("tuple range");
  function profiles(histogram) {
    const {prefix, names} = histogram;
    const offsets = new Uint32Array(p+1), packed = [], groups = [];
    const marked = new Int32Array(comp).fill(-1), left = new Uint16Array(comp), right = new Uint16Array(comp);
    const touched = new Uint32Array(comp), maxRight = new Int32Array(base), groupAt = new Uint32Array(base);
    for (let r=0; r<p; r++) {
      let used=0, highest=0;
      for (let i=prefix[r]; i<prefix[r+1]; i++) {
        const id=names[i], g=(id>>1)%comp;
        if (marked[g]!==r) {marked[g]=r;left[g]=0;right[g]=0;touched[used++]=g;}
        if(id&1)right[g]++;else left[g]++;
        if(left[g]>=base || right[g]>=base)throw Error("published full-mask bound exceeded");
      }
      maxRight.fill(-1);
      for(let t=0;t<used;t++) {
        const g=touched[t],a=left[g],b=right[g];
        if (b>maxRight[a]) {maxRight[a]=b;groupAt[a]=g;}
        if (a>highest) highest=a;
      }
      if (!used) {packed.push(0);groups.push(0);}
      let last=-1;
      for(let a=highest;a>=0;a--)if(maxRight[a]>last) {
        last=maxRight[a];packed.push(a*base+last);groups.push(groupAt[a]);
      }
      offsets[r+1]=packed.length;
    }
    return {offsets,packed:Uint32Array.from(packed),groups:Uint16Array.from(groups)};
  }
  const tables=histograms.map(profiles), results=[];
  function residues(r, chart) {return (r-chart.add+p)%p;}
  function translateClass(g, chart) {return ((chart.sign*g+chart.offset)%comp+comp)%comp;}
  for(const [j,k] of [[0,3],[1,4],[2,5]]) {
    const ca=charts[j], cb=charts[k], ta=tables[ca.rep], tb=tables[cb.rep];
    const seen=new Map();
    for(let r=0;r<p;r++){
      const u=residues(r,ca),v=residues(r,cb);
      for(let ia=ta.offsets[u];ia<ta.offsets[u+1];ia++)for(let ib=tb.offsets[v];ib<tb.offsets[v+1];ib++){
        const key=ta.packed[ia]*base**2+tb.packed[ib];
        if(!seen.has(key))seen.set(key,[r,translateClass(ta.groups[ia],ca),translateClass(tb.groups[ib],cb)]);
      }
    }
    const skyline=[];
    function data(key){const b2=base**2,l=Math.floor(key/b2),t=key%b2;return [Math.floor(l/base),l%base,Math.floor(t/base),t%base];}
    for(const key of Array.from(seen.keys()).sort((u,v)=>v-u)){
      const v=data(key);
      if(!skyline.some(w=>w[1]>=v[1]&&w[2]>=v[2]&&w[3]>=v[3]))skyline.push([...v,...seen.get(key)]);
    }
    for(const key of seen.keys()){const v=data(key);if(!skyline.some(w=>v.every((t,i)=>w[i]>=t)))throw Error("incomplete frontier")}
    results.push({phases:[j,k],frontier:skyline});
  }
  return {mask,complement:comp,results};
}

function partialFour(row, api, masks) {
  const {D,prime,mode,support,exact_period:period}=row;
  const {dimensions,fastFib}=api;
  dimensions(row);
  const isPeriod = n => fastFib(n,prime).join() === "0,1";
  if (!isPeriod(period) || api.primeDivisors(period).some(q => isPeriod(period/q))) throw Error("incorrect exact period");
  const half=period/2,delta=fastFib(half,prime)[0]**2%prime,charts=[];
  const reps=mode===1?[0]:[0,1];
  for(const rep of reps){
    if(charts[rep])continue;
    charts[rep]={rep,sign:1,offset:0,add:0};
    const queue=[rep];
    for(let i=0;i<queue.length;i++){
      const j=queue[i],c=charts[j];
      const moves=[[(j+half)%6,{rep,sign:c.sign,offset:c.offset+Math.floor((j+half)/6),add:(c.add+(j%2?prime-delta:delta))%prime}],
        [(6-j)%6,{rep,sign:-c.sign,offset:-c.offset-(j?1:0),add:c.add}]];
      for(const [next,chart] of moves) if(!charts[next]){charts[next]=chart;queue.push(next)}
    }
  }
  if(charts.length!==6||charts.some(c=>!c))throw Error("phase chart");
  const xs=[2,4].map(h=>Array.from({length:D},(_,s)=>fastFib(6*s+h,prime)[0]));
  const histograms=reps.map(j=>{
    const ys=Array.from({length:D},(_,t)=>fastFib(6*t+j,prime)[0]**2%prime);
    const prefix=new Uint32Array(prime+1);
    for(const side of xs)for(const x of side)for(const y of ys)prefix[(x+y)%prime+1]++;
    for(let r=0;r<prime;r++)prefix[r+1]+=prefix[r];
    const names=new Uint16Array(2*D*D),next=prefix.slice(0,prime);
    for(let side=0;side<2;side++)for(const x of xs[side])for(let t=0;t<D;t++)names[next[(x+ys[t])%prime]++]=2*t+side;
    return {prefix,names};
  });
  return {prime,D,support,mode,exact_period:period,masks:masks.map(m=>fourAtFreeMask(row,m,histograms,charts))};
}
function checkRealizingClasses(row, record, fibonacciTable) {
  const {D, prime:p}=row, f=fibonacciTable(D,p);
  const sideCounts=[2,4].map(j=> {
    const values=new Uint32Array(p);
    for(let s=0;s<D;s++)values[f[6*s+j]]++;
    return values;
  });
  const squares=Array.from({length:6},(_,j)=>Array.from({length:D},(_,t)=>f[6*t+j]**2%p));
  let checks=0;
  for(const m of record.masks)for(const pair of m.results){
    for(const v of pair.frontier){
      const [j,k]=pair.phases,r=v[4],groups=[v[5],v[6]];
      for(const [h,phase] of [j,k].entries()){
        const g=groups[h];
        if(g<0||g>=m.complement)throw Error("invalid fixed class");
        const received=[0,0];
        for(let t=g;t<D;t+=m.complement){
          const need=(r-squares[phase][t]+p)%p;
          for(let s=0;s<2;s++)received[s]+=sideCounts[s][need];
        }
        if(received[0]!==v[2*h]||received[1]!==v[2*h+1])throw Error("unattained conditional count vector");
        checks+=2;
      }
    }
  }
  return checks;
}
function checkEveryClassPair(row, record, fibonacciTable) {
  const {D, prime:p}=row, f=fibonacciTable(D,p), B=2*D;
  const xs=[2,4].map(side=>Array.from({length:D},(_,s)=>f[6*s+side]));
  function ordered(j) {
    const sq=Array.from({length:D},(_,t)=>f[6*t+j]**2%p);
    const keys=new Float64Array(2*D*D), prefix=new Uint32Array(p+1);
    let at=0;
    for(let h=0;h<2;h++)for(const x of xs[h])for(let t=0;t<D;t++){
      const r=(x+sq[t])%p;
      keys[at++]=r*B+2*t+h;prefix[r+1]++;
    }
    keys.sort();
    for(let r=0;r<p;r++)prefix[r+1]+=prefix[r];
    return {keys,prefix};
  }
  function processor(table, comp) {
    const counts0=new Uint32Array(comp),counts1=new Uint32Array(comp),seen=new Int32Array(comp).fill(-1);
    const used=new Uint16Array(comp);
    return r => {
      let n=0;
      for(let i=table.prefix[r];i<table.prefix[r+1];i++){
        const id=table.keys[i]-r*B, g=(id>>1)%comp;
        if(seen[g]!==r){seen[g]=r;counts0[g]=0;counts1[g]=0;used[n++]=g}
        if(id&1)counts1[g]++;else counts0[g]++;
      }
      if(!n)return [[0,0]];
      const pairs=[];
      for(let i=0;i<n;i++){
        const g=used[i],a=counts0[g],b=counts1[g];
        if(pairs.some(q=>q[0]>=a&&q[1]>=b))continue;
        for(let k=pairs.length-1;k>=0;k--)if(a>=pairs[k][0]&&b>=pairs[k][1])pairs.splice(k,1);
        pairs.push([a,b]);
      }
      return pairs;
    };
  }
  let residueChecks=0, vectorChecks=0;
  for(const [id,[j,k]] of [[0,3],[1,4],[2,5]].entries()){
    const one=ordered(j),two=ordered(k);
    for(const m of record.masks){
      const comp=m.complement,first=processor(one,comp),second=processor(two,comp);
      const front=m.results[id].frontier;
      for(let r=0;r<p;r++){
        const left=first(r),right=second(r);
        for(const [a,b] of left)for(const [c,d] of right){
          if(!front.some(q=>q[0]>=a&&q[1]>=b&&q[2]>=c&&q[3]>=d))throw Error("class pair escapes the upper frontier");
          vectorChecks++;
        }
        residueChecks++;
      }
    }
  }
  return {residue_mask_phase_checks:residueChecks,retained_local_vector_checks:vectorChecks};
}

const inputs = file("seven-prime-fibers.json");
const listed = process.argv.slice(2).map(Number);
for (const row of inputs.filter(r => !listed.length || listed.includes(r.prime))) {
  const stored = file("four-count-masks-"+row.prime+".json");
  const api = {dimensions,fastFib,primeDivisors};
  const built = partialFour(row,api,[1,2,3,4,5,6,7]);
  if (JSON.stringify(built)!==JSON.stringify(stored)) throw Error("Primary reconstruction failed");
  const counts = checkRealizingClasses(row,stored,fibonacciTable);
  const coverage = checkEveryClassPair(row,stored,fibonacciTable);
  process.stdout.write(JSON.stringify({prime:row.prime,individual_witness_counts:counts,...coverage})+"\n");
}
