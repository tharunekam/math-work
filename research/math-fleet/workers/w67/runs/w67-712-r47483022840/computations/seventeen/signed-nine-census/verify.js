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
function directedLayer(n,parents,target,hmax) {
  const children=[], buckets=new Map(), pairs=masks(n,2);
  const allPairs=(1<<pairs.length)-1, full=(1<<n)-1;
  const byVertex=Array.from({length:n},(_,i)=>pairs.map((p,j)=> (p&(1<<i)) ? (1<<j):0).reduce((a,b)=>a|b,0));
  const inside=Array.from({length:1<<n},(_,a)=>pairs.reduce((t,p,i)=>(a&p)===p?t|(1<<i):t,0));
  let assignments=0, choices=0, labelled=0;
  for(const old of parents) {
    const seen=new Set(), wanted=target-old.length, oldD=Array.from({length:n},(_,v)=>old.filter(t=>t&(1<<v)).length);
    const forbidden=old.map(t=>inside[t]), missing=n*(n-1)*(n-2)/6-old.length;
    const domains=Array.from({length:n},(_,v)=>{
      const conflict=old.filter(t=>t&(1<<v)).map(t=>t^(1<<v));
      return Array.from({length:1<<n},(_,m)=>m).filter(m=>!(m&(1<<v))&&conflict.every(p=>(p&m)!==p))
        .map(m=>[m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]);
    });
    const rows=[];
    function takeLink(link) {
      if(seen.has(link))return;
      seen.add(link);
      if(forbidden.some(f=>(f&link)===f))return;
      if(oldD.some((d,i)=>d+pop(link&byVertex[i])<wanted))return;
      labelled++;
      const child=old.concat(pairs.flatMap((p,i)=>(link&(1<<i))?[p|(1<<n)]:[]));
      const key=signature(n+1,child);let bucket=buckets.get(key);
      if(!bucket)buckets.set(key,bucket=[]);
      if(!bucket.some(e=>isomorphic(n+1,child,e))){bucket.push(child);children.push(child);}
    }
    function attach(hold) {
      assignments++;
      const rowPairs=rows.map((r,i)=>inside[r|(1<<i)] & byVertex[i]);
      const from=new Int32Array(1<<n);
      for(let b=1;b<=full;b++){const i=b&-b;from[b]=from[b^i]|rowPairs[31-Math.clz32(i)];}
      for(let out=0;out<=full;out++) {
        let avail=full^out;
        for(let inc=avail;;inc=(inc-1)&avail) {
          const link=allPairs&~(inside[out]|from[inc]), holes=pop(link)-wanted;
          if(holes>=0&&holes<=hmax-hold) {
            choices++;
            if(holes===0)takeLink(link);
            else if(holes===1)for(let p=link;p;p&=p-1)takeLink(link^(p&-p));
            else throw Error("only zero/one new holes supported");
          }
          if(!inc)break;
        }
      }
    }
    function assign(v,F) {
      if(v===n){if(F>=missing-hmax)attach(missing-F);return;}
      let max=F, own=null;
      for(let i=v;i<n;i++){
        let forbidden=0;for(let j=0;j<v;j++)if(rows[j]&(1<<i))forbidden|=1<<j;
        const domain=domains[i].filter(([m])=>!(m&forbidden));max+=domain[0][1];
        if(i===v)own=domain;
      }
      if(max<missing-hmax)return;
      for(const [m,f] of own){rows[v]=m;assign(v+1,F+f);}
    }
    assign(0,0);
  }
  return {children,assignments,choices,labelled};
}
function tightBoundCensus(){
  const out=[];
  const holes=(n,e,h)=>forkDecision(n,e,n*(n-1)*(n-2)/6-e.length-h).exists;
  const five=[...layer(4,[masks(4,3).slice(1)],6).children,...layer(4,[masks(4,3).slice(1)],7).children];
  const six=[12,13,14].flatMap(e=>layer(5,five,e).children);
  const seven=[21,22,23].flatMap(e=>layer(6,six,e).children);
  const seven0=seven.filter(e=>holes(7,e,0)),seven1=seven.filter(e=>e.length>=22 && holes(7,e,1));
  function ordinary(n,seeds,target,h) {
    const a=layer(n-1,seeds,target), good=a.children.filter(e=>holes(n,e,h));
    out.push({method:"ordinary",n,target,h,parents:seeds.length,labelled:a.labelled,candidates:a.children.length,passed:good.length});
    return good;
  }
  function directed(n,seeds,target,h) {
    const a=directedLayer(n-1,seeds,target,h);
    out.push({method:"directed",n,target,h,parents:seeds.length,assignments:a.assignments,
      choices:a.choices,labelled:a.labelled,passed:a.children.length});
    return a.children;
  }
  const e33=directed(8,seven0,33,0), e34=ordinary(8,seven0.filter(e=>e.length>=22),34,0);
  const e34h1=ordinary(8,seven1,34,1),e35h1=ordinary(8,seven1,35,1);
  if(e33.length!==195||e34.length!==4||e34h1.length!==362||e35h1.length!==30)throw Error("parent count");
  if(directed(9,e33.concat(e34),49,0).length||directed(9,e34h1.concat(e35h1),51,1).length)throw Error("order nine");
  const e36=layer(7,seven.filter(e=>e.length===23),36).children;
  if(ordinary(9,e36,53,2).length)throw Error("53 ordinary and at most two holes");
  const caps={9:48};
  for(let n=10;n<=17;n++)caps[n]=Math.floor(n*caps[n-1]/(n-3));
  return {census:out,upperBoundOnOrdinaryMinusTwiceHoles:caps};
}
console.log(JSON.stringify(tightBoundCensus(),null,2));

