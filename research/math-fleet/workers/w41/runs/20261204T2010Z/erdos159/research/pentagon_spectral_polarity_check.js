"use strict";

// Run with node pentagon_spectral_polarity_check.js.
// Field elements in F_{p²} are encoded as a+pb for a+b√t with t nonsquare mod p.
function insist(ok, message) { if (!ok) throw Error(message); }
function field(p, ext) {
  const q=ext?p*p:p, baseSquares=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p));
  let t=2;while(baseSquares.has(t))t++;
  const add=Array.from({length:q},()=>new Uint8Array(q));
  const mul=Array.from({length:q},()=>new Uint8Array(q));
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){
    const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);
    add[x][y]=(a+c)%p+p*((b+d)%p);
    mul[x][y]=(a*c+t*b*d)%p+p*((a*d+b*c)%p);
  }
  const squares=new Set(Array.from({length:q-1},(_,i)=>mul[i+1][i+1]));
  const inv=new Uint8Array(q);for(let x=1;x<q;x++)inv[x]=mul[x].indexOf(1);
  insist([...inv.slice(1)].every(x=>x>0),"inverse missing");
  return {p,q,add,mul,squares,inv};
}
function popcount(x) {
  x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);
  return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
function solve(p,ext){
  const {q,add,mul,squares,inv}=field(p,ext);
  const pts=[];
  for(let x=0;x<q;x++)for(let y=0;y<q;y++)pts.push([1,x,y]);
  for(let y=0;y<q;y++)pts.push([0,1,y]);pts.push([0,0,1]);
  const dot=(u,v)=>add[add[mul[u[0]][v[0]]][mul[u[1]][v[1]]]][mul[u[2]][v[2]]];
  const X=pts.filter(u=>dot(u,u)!==0&&!squares.has(dot(u,u)));
  const n=X.length,h=squares.has(p-1)?1:-1,d=(q+h)/2;
  insist(n===q*(q-h)/2,"vertex count");
  // Check all common-perpendicular counts, including the diagonal q+1.
  const gram=new Uint8Array(n*n);
  for(const pt of pts){
    const nb=[];for(let i=0;i<n;i++)if(dot(X[i],pt)===0)nb.push(i);
    for(const i of nb)for(const j of nb)gram[i*n+j]++;
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)insist(gram[i*n+j]===(i===j?q+1:1),"ambient Gram");
  const adj=Array.from({length:n},()=>[]), lookup=new Map();
  X.forEach((pt,i)=>lookup.set(pt.join(","),i));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(dot(X[i],X[j])===0){adj[i].push(j);adj[j].push(i);}
  insist(adj.every(x=>x.length===d),"degree");
  const w=Math.ceil(n/32),spheres=Array.from({length:n},()=>new Uint32Array(w));
  for(let i=0;i<n;i++){
    const sp=spheres[i];
    for(const j of adj[i])for(const k of adj[j])if(i!==k){
      const bit=1<<(k%32);insist(!(sp[k>>>5]&bit),"four-cycle");
      sp[k>>>5]|=bit;
    }
    for(const j of adj[i])insist(!(sp[j>>>5] & (1<<(j%32))),"triangle");
  }
  let min=Infinity,max=0,entries=0;
  for(let i=0;i<n;i++)for(const j of adj[i])if(j<i){
    let count=0;for(let wj=0;wj<w;wj++)count+=popcount(spheres[i][wj]&spheres[j][wj]);
    min=Math.min(min,count);max=Math.max(max,count);entries++;
  }
  insist(min===max && (entries*min)%5===0,"nonuniform loads");
  const result={q,order:n,degree:d,all_edge_loads:min,checked_edges:entries,
    pentagons:entries*min/5,ambient_gram_entries:n*n};
  if(ext){
    const coset=new Uint8Array(q), indices=[];
    for(let y=1;y<q;y++)if(!coset[y]){
      indices.push(y);for(let k=1;k<p;k++)coset[mul[y][k]]=y;
    }
    const byC=Array.from({length:q},()=>[]), chosen=[];
    for(let x=0;x<p;x++)for(let y=1;y<q;y++){
      const idx=lookup.get([1,x,y].join(","));
      if(idx!==undefined)byC[coset[y]].push(idx);
    }
    const seen=new Set();
    for(const u of indices){
      if(seen.has(u))continue;
      const v=coset[inv[u]];seen.add(u);seen.add(v);
      if(u===v)continue;
      const heavier=byC[u].length>=byC[v].length?u:v;chosen.push(...byC[heavier]);
    }
    const picked=new Set(chosen);
    for(const i of chosen)for(const j of adj[i])insist(!picked.has(j),"coset family has an edge");
    const fourBound=(p-2)*(p-1)*(p-3);
    insist(4*chosen.length>=fourBound,"quantitative independent set");
    result.selected_independent_set=chosen.length;result.four_times_guaranteed_bound=fourBound;
  }
  return result;
}
const cases=[[3,false],[5,false],[7,false],[11,false],[13,false],[17,false],[19,false],
  [3,true],[5,true],[7,true]];
console.log(JSON.stringify(cases.map(([p,ext])=>solve(p,ext)),null,2));
