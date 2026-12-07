"use strict";

// A K4-free ordinary 3-graph is stored by its vertex-mask triples.
function pop(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}
function masks(n, k) {
  return Array.from({length: 1 << n}, (_, m) => m).filter(m => pop(m) === k);
}
function code(n, edges) {
  const set = new Set(edges);
  let bits = 0n;
  masks(n, 3).forEach((t,i) => { if (set.has(t)) bits |= 1n << BigInt(i); });
  return bits.toString(16);
}
function isomorphic(n, left, right) {
  const degree = edges => Array.from({length: n}, (_,v) =>
    edges.filter(t => t & (1 << v)).length);
  const d = degree(left), e = degree(right), rightSet = new Set(right);
  const mapped = Array(1 << n).fill(0);
  function match(v, used) {
    if (v === n) return true;
    for (let j = 0; j < n; j++) {
      if ((used & (1 << j)) || d[v] !== e[j]) continue;
      for (let m = 0; m < (1 << v); m++) mapped[m | (1 << v)] = mapped[m] | (1 << j);
      if (left.some(t => t >= (1 << v) && t < (2 << v) && !rightSet.has(mapped[t]))) continue;
      if (match(v+1, used | (1 << j))) return true;
    }
    return false;
  }
  return match(0, 0);
}
function signature(n, edges) {
  const row = Array.from({length:n},(_,i) => {
    const link = edges.filter(t=>t & (1<<i));
    return link.length + "." + Array.from({length:n},(_,j)=>i===j?-1:link.filter(t=>t & (1<<j)).length).sort((a,b)=>a-b).join("");
  });
  const ordered = row.slice().sort();
  const ranks = row.map(r=>ordered.indexOf(r));
  return ordered.join("/") + ":" + edges.map(t=>{
    let s=[];for(let i=0;i<n;i++) if(t & (1<<i))s.push(ranks[i]);return s.sort((a,b)=>a-b).join("");
  }).sort().join("/");
}
function layer(n, parents, target) {
  const children=[], buckets=new Map();let labelled=0;
  for(const old of parents) {
    const wanted=target-old.length, bit=new Set(old), degree=Array.from({length:n},(_,i)=>old.filter(t=>t & (1<<i)).length);
    const rows=[],added=Array(n).fill(0),oldThree=Array.from({length:n},(_,v)=>masks(v,2).filter(p=>bit.has(p|(1<<v))));
    function visit(v,total) {
      if(v===n) {
        if(total!==wanted || degree.some((d,i)=>d+added[i]<wanted)) return;
        const child=old.slice();for(let j=0;j<n;j++) for(let i=0;i<j;i++)
          if(rows[j] & (1<<i)) child.push((1<<i)|(1<<j)|(1<<n));
        labelled++;
        const key=signature(n+1,child);let bucket=buckets.get(key);
        if(!bucket) buckets.set(key,bucket=[]);
        if(!bucket.some(other=>isomorphic(n+1,child,other))){bucket.push(child);children.push(child);}
        return;
      }
      let blockers=oldThree[v].filter(p=>{
        const hi=31-Math.clz32(p), lo=p^(1<<hi);return rows[hi] & lo;
      });
      for(let row=0;row<(1<<v);row++) {
        const d=pop(row), left=n*(n-1)/2-v*(v+1)/2;
        if(total+d>wanted || total+d+left<wanted || degree[v]+d+n-1-v<wanted)continue;
        if(blockers.some(p=>(row&p)===p))continue;
        if(degree.some((count,i)=>i<v&&count+added[i]+((row>>i)&1)+n-1-v<wanted))continue;
        rows[v]=row;added[v]+=d;for(let i=0;i<v;i++)added[i]+=(row>>i)&1;
        visit(v+1,total+d);
        added[v]-=d;for(let i=0;i<v;i++)added[i]-=(row>>i)&1;
      }
    }
    visit(0,0);
  }
  return {labelled,children};
}
// A row is any ordinary-link-independent destination set. Singles and the
// empty set produce no forks; replacing any singleton by the empty row
// preserves the fork count. Orientation is enforced by removing reverse arcs
// from all future rows, and the remaining row maxima upper-bound total forks.
function forkDecision(n, edges, target) {
  const active=[], best=[], row=[], allowed=[], chosen=[];
  let upper=0, nodes=0;
  for(let v=0;v<n;v++){
    const conflicts=edges.filter(t=>t & (1<<v)).map(t=>t^(1<<v));
    const bound=new Uint8Array(1<<n), pick=new Uint16Array(1<<n);
    for(let m=1;m<(1<<n);m++){
      if(m & (1<<v)) {bound[m]=bound[m^(1<<v)];pick[m]=pick[m^(1<<v)];continue;}
      if(conflicts.every(p=>(p&m)!==p)) {const d=pop(m);bound[m]=d*(d-1)/2;pick[m]=d>1?m:0;continue;}
      for(let bits=m;bits;bits &= bits-1){
        const sub=m^(bits & -bits);if(bound[sub]>bound[m]){bound[m]=bound[sub];pick[m]=pick[sub];}
      }
    }
    best.push(bound);row.push(pick);
    allowed.push(((1<<n)-1)^(1<<v));chosen.push(pick[allowed[v]]);upper+=bound[allowed[v]];
  }
  function visit(cap) {
    nodes++;if(cap<target)return false;
    let p=-1,q=-1,priority=-1;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++) {
      if(!(chosen[i] & (1<<j)) || !(chosen[j] & (1<<i)))continue;
      const gain=best[i][allowed[i]]-best[i][allowed[i]^(1<<j)] + best[j][allowed[j]]-best[j][allowed[j]^(1<<i)];
      if(gain>priority){p=i;q=j;priority=gain;}
    }
    if(p<0)return true;
    for(const [i,j] of [[p,q],[q,p]]){
      const previous=allowed[i], next=previous^(1<<j), old=chosen[i];
      allowed[i]=next;chosen[i]=row[i][next];
      const found=visit(cap-best[i][previous]+best[i][next]);
      allowed[i]=previous;chosen[i]=old;
      if(found)return true;
    }
    return false;
  }
  const exists=visit(upper);return {exists,nodes};
}
function verify() {
  const four = [masks(4,3).slice(1)], stages = [];
  function extend(n,seeds,e) {
    const {labelled,children} = layer(n,seeds,e);
    stages.push({vertices:n+1,ordinary:e,labelled,types:children.length});
    return children;
  }
  const five=extend(4,four,7),six=extend(5,five,14),seven=extend(6,six,23);
  if (extend(6,six,24).length) throw Error("E24 on seven");
  const eight=extend(7,seven,36);
  if (eight.length !== 6) throw Error("eight-vertex list mismatch");
  const decisions = eight.map(edges => ({mask:code(8,edges),
    atMostOneHole:forkDecision(8,edges,19), twoHoles:forkDecision(8,edges,18)}));
  if (decisions.some(r=>r.atMostOneHole.exists || !r.twoHoles.exists)) throw Error("minimum holes");
  return {stages,decisions};
}
function decideLift(n,parents,target,hmax) {
 const pair=masks(n,2), full=(1<<n)-1, limb=p=>pair.indexOf(p);
 const remaining=Array.from({length:1<<n},(_,bits)=>{
  let a=0,b=0;pair.forEach((p,i)=>{if((p&bits)===p) {if(i<26)a|=1<<i;else b|=1<<(i-26)}});return [a,b];
 });
 const allLo=remaining[full][0],allHi=remaining[full][1];
 let stats={parents:0,assignments:0,choices:0,maximalLinks:0};
 for(const old of parents){
  stats.parents++;const targetLink=target-old.length, missing=n*(n-1)*(n-2)/6-old.length;
  const triples=old.map(t=>remaining[t]);
  const vertexPairs=Array.from({length:n},(_,v)=>[allLo^remaining[full^(1<<v)][0],allHi^remaining[full^(1<<v)][1]]);
  const domain=Array.from({length:n},(_,v)=>{
   let conflicts=old.filter(t=>t&(1<<v)).map(t=>t^(1<<v));
   return Array.from({length:1<<n},(_,m)=>m).filter(m=>!(m&(1<<v))&&conflicts.every(p=>(p&m)!==p))
    .map(m=>[m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]);
  });
  const rows=[];let witness=null;
  function attach(oldH) {
   stats.assignments++;
   const lo=new Uint32Array(1<<n),hi=new Uint32Array(1<<n),degrees=new Uint16Array(1<<n);
   for(let k=1;k<=full;k++){
    const b=k&-k,i=31-Math.clz32(b),a=remaining[rows[i]|b];
    lo[k]=lo[k^b]|(a[0]&vertexPairs[i][0]);hi[k]=hi[k^b]|(a[1]&vertexPairs[i][1]);
    degrees[k]=degrees[k^b]+pop(rows[i]);
   }
   let cached=new Map();
   for(let out=0;out<=full;out++){
    const left=full^out, star=pop(out)*(pop(out)-1)/2, ol=remaining[out][0],oh=remaining[out][1];
    for(let inc=left;;inc=(inc-1)&left){
     const holes=pair.length-star-degrees[inc]-targetLink;
     if(holes>=0&&holes<=hmax-oldH){
      stats.choices++;
      const a=allLo&~(ol|lo[inc]),b=allHi&~(oh|hi[inc]),key=String(a)+','+String(b);
      if(!cached.has(key)){
       cached.set(key,true);stats.maximalLinks++;
       const cliques=triples.filter(([x,y])=>(x&a)===x&&(y&b)===y);
       function hit(x,y,k){
        const q=cliques.find(([aa,bb])=>!(aa&x)&&!(bb&y));
        if(!q)return [x,y];
        if(k===0)return null;
        for(let bits=q[0];bits;bits&=bits-1){let z=hit(x|(bits&-bits),y,k-1);if(z)return z;}
        for(let bits=q[1];bits;bits&=bits-1){let z=hit(x,y|(bits&-bits),k-1);if(z)return z;}
        return null;
       }
       const killed=hit(0,0,holes);
       if(killed){
        let [u,v]=killed;
        for(let i=0;pop(u)+pop(v)<holes&&i<pair.length;i++){
         if(i<26){if(a&(1<<i))u|=1<<i;}else if(b&(1<<(i-26)))v|=1<<(i-26);
        }
        const chosen=pair.filter((p,i)=>i<26 ? ((a&~u)&(1<<i)) : ((b&~v)&(1<<(i-26))));
        witness={parent:old,child:old.concat(chosen.map(p=>p|(1<<n))), rows:rows.map((r,i)=>inc&(1<<i)?r|(1<<n):r).concat([out]),oldH,newH:holes};
        return true;
       }
      }
     }
     if(inc===0)break;
    }
   }
   return false;
  }
  function assign(v,F){
   if(v===n)return F>=missing-hmax&&attach(missing-F);
   let max=F,own=null;
   for(let i=v;i<n;i++){let forbidden=0;for(let j=0;j<v;j++)if(rows[j]&(1<<i))forbidden|=1<<j;
    const d=domain[i].filter(([m])=>!(m&forbidden));max+=d[0][1];if(i===v)own=d;}
   if(max<missing-hmax)return false;
   for(const [m,f] of own){rows[v]=m;if(assign(v+1,F+f))return true;}return false;
  }
  if(assign(0,0))return {stats,witness};
 }
 return {stats,witness:null};
}
const fs=require("node:fs");
const n=11,triples=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)triples.push((1<<i)|(1<<j)|(1<<k));
const parents=fs.readFileSync("E100-H5.txt","utf8").trim().split("\n").map(w=>triples.filter((t,i)=>w[i]==="1"));
console.log(JSON.stringify(decideLift(11,parents,131,5)));

