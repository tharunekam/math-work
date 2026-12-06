"use strict";

// Exact integer checks use Number after each bounded arithmetic operation.
function integer(x) {
  if (!Number.isSafeInteger(x)) throw Error("integer out of range");
  return x;
}
function multiply(a,b) {
  const out=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++)
    out[i+j]=integer(out[i+j]+integer(a[i]*b[j]));
  return out;
}
const orders=[1,3,5,7,9];
const degrees=[1,2,4,6,6];
const oddPolynomials=[[1,-1],[1,1,1],[1,1,1,1,1],[1,1,1,1,1,1,1],[1,0,0,1,0,0,1]];
function cyclotomic(i,k) {
  if(!k) return oddPolynomials[i];
  const scale=2**(k-1);
  if(i===0) {const f=Array(scale+1).fill(0);f[0]=f[scale]=1;return f;}
  const p=oddPolynomials[i],f=Array((p.length-1)*scale+1).fill(0);
  for(let j=0;j<p.length;j++) f[j*scale]=(j%2?-1:1)*p[j];
  return f;
}
const cache=new Map;
function factors(orderIndex,exponent) {
  const key=orderIndex+","+exponent;
  if(cache.has(key)) return cache.get(key);
  const result=[];
  function walk(k,left,p) {
    const weight=k===0?1:2**(k-1);
    if(weight>exponent) {if(left===0)result.push(p);return;}
    const f=cyclotomic(orderIndex,k);
    for(let v=0;v*weight<=left;v++) {
      walk(k+1,left-v*weight,p);
      if((v+1)*weight<=left)p=multiply(p,f);
    }
  }
  walk(0,exponent,[1]);cache.set(key,result);return result;
}
function eachDenominator(exponents,visit) {
  let options=exponents.map((e,i)=>factors(i,e));
  function walk(i,p) {
    if(i===orders.length){visit(p);return;}
    for(let f of options[i])walk(i+1,multiply(p,f));
  }
  walk(0,[1]);
}
function baseline(host) {
  const e=orders.map(()=>0);
  for(let w=1;w<=9;w++)if(w!==host){
    let u=w;while(u%2===0)u/=2;
    for(let i=0;i<orders.length;i++)if(u%orders[i]===0)e[i]+=w/u;
  }
  return e;
}
function profiles(host,budget) {
  const out=[],base=baseline(host);
  function walk(i,left,e) {
    if(i===orders.length){out.push(e);return;}
    for(let q=0;q*degrees[i]<=left;q++)walk(i+1,left-q*degrees[i],e.concat(base[i]+q));
  }
  walk(0,budget,[]);return out;
}
function scalar(D,N,host,limit) {
  const c=new Int8Array(limit+1),f=new Int8Array(limit+1);
  c[0]=f[0]=1;let max=0,nodes=0;
  function walk(n) {
    nodes++;max=Math.max(max,n-1);
    if(n>limit)throw Error("unexpected surviving scalar prefix");
    let base=0;
    for(let j=1;j<N.length&&j<=n;j++)base=integer(base+N[j]*f[n-j]);
    for(let j=1;j<D.length&&j<=n;j++)base=integer(base-D[j]*c[n-j]);
    const choices=n%host===0?[-1,1]:[0];
    for(let a of choices)if(Math.abs(base+a)<=1){
      c[n]=base+a; f[n]=a; walk(n+1);
    }
  }
  walk(1);return {max,nodes};
}
// All higher-row prefixes through eleven. Each node represents its aggregate
// coefficient word. Different raw rows forming the same word share a trie node.
function higherTrie(limit) {
  const raw=Array.from({length:8},()=>Array(limit+1).fill(0)), seen=Array.from({length:limit+1},()=>new Map);
  for(let row of raw)row[0]=1;
  const slots=[];
  for(let w=2;w<=9;w++)for(let i=w;i<=limit;i+=w)slots.push([w-2,i]);
  const root={seq:[1],children:new Map};seen[0].set("1",root);
  for(let mask=0;mask<2**slots.length;mask++){
    for(let j=0;j<slots.length;j++){const [w,i]=slots[j];raw[w][i]=(mask>>j&1)?1:-1;}
    let p=[1,...Array(limit).fill(0)];
    for(let row of raw) {
      const out=Array(limit+1).fill(0);
      for(let i=0;i<=limit;i++)for(let k=0;k+i<=limit;k++)out[i+k]+=p[i]*row[k];
      p=out;
    }
    let node=root;
    for(let j=1;j<=limit;j++){
      if(!node.children.has(p[j])) {
        const child={seq:p.slice(0,j+1),children:new Map};
        node.children.set(p[j],child);seen[j].set(child.seq.join(","),child);
      }
      node=node.children.get(p[j]);
    }
  }
  return seen;
}
function reciprocal() {
  const table=[];
  for(let host=1;host<=9;host++){
    let denominators=0,max=0;
    eachDenominator(baseline(host),D=>{
      denominators++;
      if(host===1) {
        // For these rows G1=0, G2,G3 are signs.
        if(D[1]!==0||Math.abs(D[2])!==1||Math.abs(D[3])!==1)return;
      }
      max=Math.max(max,scalar(D,[1],host,69).max);
    });
    table.push({host,denominators,max});
  }
  return table;
}
function rationalHigher() {
  const k=6,ell=11,rows=higherTrie(ell),prefixes=Array.from(rows[k].values());
  const table=[];
  for(let exponents of profiles(1,k)){
    let denominators=0,pairs=0,nodes=0,max=0;
    eachDenominator(exponents,D=>{
      denominators++;
      for(let start of prefixes) {
        let node=start;
        for(let n=k+1;n<=ell;n++){
          let g=0;for(let j=1;j<=n;j++)g=integer(g-D[j]*node.seq[n-j]);
          node=node.children.get(g);if(!node)break;
        }
        if(!node)continue;
        pairs++;
        const N=[];
        for(let n=0;n<=k;n++){
          let v=0;for(let j=0;j<=n;j++)v=integer(v+D[j]*node.seq[n-j]);N[n]=v;
        }
        while(N[N.length-1]===0)N.pop();
        const z=scalar(D,N,1,69);nodes+=z.nodes;max=Math.max(max,z.max);
      }
    });table.push({exponents,denominators,pairs,nodes,max});
  }
  return {trie:[...rows].map(x=>x.size),table};
}
function sharpExample(){
  const host="++-----+++-+++---++++---+---+-+++--++--+++----++--+-+++---++++-+-+-+-";
  const high=68;let p=Array.from(host,s=>s==="+"?1n:-1n);
  if(p.length!==high+1)throw Error("incomplete word");
  for(let w=2;w<=9;w++) {
    const ratio=(84>>(w-2))&1?-1n:1n;
    for(let j=w;j<=high;j++)p[j]+=ratio*p[j-w];
  }
  if(p.some(x=>x< -1n||x>1n))throw Error("incorrect sharp word");
  return high;
}
function run(){return {reciprocal:reciprocal(),rational:rationalHigher(),genuine_flat:sharpExample()};}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
