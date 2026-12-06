"use strict";
const fs=require("node:fs");
const {projectedSearch}=require("./projected-search-lifts.js");
const sets=[1,3,5,7,9], prime=16777213;
function multiply(a,row,k) {
  const b=new Int32Array(a.length);
  for (let j=0;j<row.length;++j)
    for (let d=j*k;d<a.length;++d) b[d]+=row[j]*a[d-j*k];
  return b;
}
function unit(n) {const a=new Int32Array(n+1); a[0]=1; return a;}
function ratio(row) {
  const r=[];
  for (let j=0;2*j+1<row.length;++j) {
    let v=row[2*j+1];
    for (let t=1;t<=j;++t) v-=row[2*t]*r[j-t];
    r.push((v%prime+prime)%prime);
  }
  return r;
}
function run(packet,m=59,through=99,rawPrefix=51,maxLeaves=350,maxLifts=1024,nextEven=false) {
  if (!Number.isSafeInteger(m) || m < 1) throw Error("positive integer half-horizon required");
  const N = 2 * m + 1;
  const unsigned = Array(N + 2).fill(0n);
  unsigned[0] = 1n;
  for (let k = 1; k <= 9; ++k)
    for (let degree = k; degree <= N + 1; ++degree) unsigned[degree] += unsigned[degree - k];
  if (unsigned[N + 1] >= 2147483648n) throw Error("horizon exceeds exact Int32 coefficient bound");
  if (!Array.isArray(packet.rows) || packet.rows.length !== 9) throw Error("nine input rows required");
  const seed = packet.rows.map(row => {
    const signs = Array.isArray(row) ? row.slice() :
      [1, ...Array.from(row, sign => sign === "+" ? 1 : sign === "-" ? -1 : NaN)];
    if (signs[0] !== 1 || signs.some(sign => sign !== 1 && sign !== -1))
      throw Error("invalid input sign row");
    return signs;
  });
  let c0=unit(seed[0].length-1);
  seed.forEach((s,i)=>{c0=multiply(c0,s,i+1);});
  const guide=[...sets.map(k=>ratio(seed[k-1])),ratio(c0)];
  const p=Array(m+1).fill(0); p[0]=1;
  for(let k=1;k<=4;++k) for(let j=k;j<=m;++j) p[j]+=p[j-k];
  function vertex() {return {children:new Map(),sample:null};}
  const tree=vertex();
  let leaves=0,filtered=0,trials=0,eligible=0,unique=0,limited=0;
  function collect(lists) {
    ++leaves;
    const options=lists.map((arr,i)=>{
      const original=i===5?c0:seed[sets[i]-1];
      const prefix=i===5?rawPrefix:Math.floor(rawPrefix/sets[i]);
      function score(a) {
        const at=a.findIndex((v,j)=>v!==original[j]);return at<0?999:at;
      }
      return arr.filter(a=>a.slice(0,prefix+1).every((v,j)=>v===original[j]))
        .sort((a,b)=>score(b)-score(a));
    });
    const size=options.reduce((a,b)=>a*b.length,1);
    if(!size){++filtered;return leaves>=maxLeaves;}
    if(size>maxLifts) ++limited;
    let used=0;
    const oddRows=[];
    function add(c,q) {
      const g=[];
      for (let n=0;n<=m;++n) {
        let v=c[2*n];
        for (let t=1;t<=n;++t) v-=q[2*t]*g[n-t];
        if (Math.abs(v)>p[n]) return;
        g.push(v);
      }
      ++eligible;
      let t=tree;
      const sample={odds:[...oddRows],flat:c};
      for(const value of g) {
        if(!t.sample) t.sample=sample;
        if(!t.children.has(value)) t.children.set(value,vertex());
        t=t.children.get(value);
      }
      if(!t.sample){t.sample=sample;++unique;}
    }
    function pick(i,q) {
      if(used>=maxLifts) return;
      if(i===5) {
        for(const c of options[5]) {
          if(used++>=maxLifts) break;
          ++trials; add(c,q);
        }
        return;
      }
      for(const row of options[i]) {
        oddRows[i]=row;
        pick(i+1,multiply(q,row,sets[i]));
        if(used>=maxLifts) break;
      }
    }
    pick(0,unit(N));
    return leaves>=maxLeaves;
  }
  const proj=projectedSearch(N,0,1,15,30000,{guide,through,onTerminal:collect});
  const signs=Array.from({length:5},()=>new Int8Array(m+1));
  const partial=Array.from({length:5},()=>unit(m));
  signs.forEach(a=>a[0]=1);
  const divisors=Array.from({length:m+1},(_,j)=>[1,2,3,4].filter(k=>j%k===0));
  let best=0,visits=0,saved=null;
  let found=false, extension=null, fullPrefixesRejected=0;
  function extendNextEven() {
    const degree = N + 1;
    const rows = Array.from({length:9}, (_,i) =>
      (i%2===0 ? saved.oddRows[i/2] : saved.evenRows[(i-1)/2])
        .slice(0, 1+Math.floor(N/(i+1))));
    let product = unit(degree);
    rows.forEach((row,i) => { product=multiply(product,row,i+1); });
    const fresh = [1,2,3,4,5,6,7,8,9].filter(k => degree%k===0);
    for (let choice=0;choice<2**fresh.length;++choice) {
      const values=fresh.map((_,i) => choice>>i&1 ? -1 : 1);
      if (Math.abs(product[degree]+values.reduce((a,b)=>a+b,0))>1) continue;
      fresh.forEach((k,i)=>rows[k-1].push(values[i]));
      return {degree,rows};
    }
    return null;
  }
  function match(d,node) {
    ++visits;
    if(d-1>best) {
      best=d-1;
      saved={oddRows:node.sample.odds,
        evenRows:signs.slice(1).map((r,i)=>Array.from(r.slice(0,1+Math.floor(best/(i+1))))),
        flat:node.sample.flat.slice(0,2*best+2)};
    }
    if(d>m) {
      saved={oddRows:node.sample.odds,
        evenRows:signs.slice(1).map((r,i)=>Array.from(r.slice(0,1+Math.floor(m/(i+1))))),
        flat:node.sample.flat.slice(0,N+1)};
      if(nextEven) {
        extension=extendNextEven();
        if(!extension) {++fullPrefixesRejected;return;}
      }
      found=true;
      return;
    }
    const base=[0,0,0,0,0]; let drift=0;
    for(let k=1;k<=4;++k) {
      for(let j=1;j*k<d;++j) base[k]+=signs[k][j]*partial[k-1][d-k*j];
      drift+=base[k];
    }
    const fresh=divisors[d];
    for(let choice=0;choice<2**fresh.length;++choice) {
      let v=drift;
      fresh.forEach((k,j)=>{signs[k][d/k]=(choice>>j)&1?-1:1;v+=signs[k][d/k];});
      const next=node.children.get(v);
      if(!next) continue;
      for(let k=1;k<=4;++k)
        partial[k][d]=partial[k-1][d]+base[k]+(d%k===0?signs[k][d/k]:0);
      match(d+1,next);
      if(found) return;
    }
  }
  if(tree.children.has(1)) match(1,tree.children.get(1));
  if(!saved) return {leaves,trials,unique,visits,best:0};
  const degree=extension ? extension.degree : 2*best+1;
  const rows=extension ? extension.rows :
    Array.from({length:9},(_,i)=>(i%2===0?saved.oddRows[i/2]:saved.evenRows[(i-1)/2])
      .slice(0,1+Math.floor(degree/(i+1))));
  let product=unit(degree);
  rows.forEach((r,i)=>{
    if(r.length!==1+Math.floor(degree/(i+1)) || r[0]!==1 || r.some(c=>Math.abs(c)!==1))
      throw Error("invalid row");
    product=multiply(product,r,i+1);
  });
  if(product.some((v,i)=>Math.abs(v)>1 || (i<saved.flat.length && v!==saved.flat[i]))) throw Error("ninefold check");
  return {degree,rows:rows.map(r=>r.slice(1).map(c=>c===1?"+":"-").join("")),
    leaves,filtered,trials,eligible,unique,limited,projectedVisits:proj.visits,fourRowVisits:visits,
    nextEvenRequired:!!nextEven,nextEvenFound:!!extension,fullPrefixesRejected};
}
if(require.main===module) {
  const [, , file,...args]=process.argv;
  console.log(JSON.stringify(run(JSON.parse(fs.readFileSync(file,"utf8")),...args.map(Number))));
}
module.exports={run};
