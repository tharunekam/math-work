"use strict";
// node projected-search.js N [shard=0] [parts=1] [anchor=15] [limit=0]
// An uncapped run has limit=0. An incomplete run gives no exhaustion result.
function projectedSearch(N, shard=0, parts=1, anchor=15, limit=0, control={}) {
  if (!Number.isInteger(N) || N<1 || N%2===0) throw Error("positive odd horizon required");
  if (!Number.isInteger(parts) || !Number.isInteger(shard) || parts<1 || shard<0 || shard>=parts)
    throw Error("invalid shard");
  if (parts>1 && (!Number.isInteger(anchor) || anchor<1 || anchor>N || anchor%2===0))
    throw Error("anchor must be an odd degree within the horizon");
  if (!Number.isSafeInteger(limit) || limit<0) throw Error("invalid visit limit");
  const prime=16777213;
  for (let i=2;i*i<=prime;++i) if (prime%i===0) throw Error("nonprime modulus");
  const multiplicity=Array(N+1).fill(0n);
  multiplicity[0]=1n;
  for (const k of [1,1,3,5,7,9]) for (let i=k;i<=N;++i) multiplicity[i]+=multiplicity[i-k];
  if (multiplicity[N]>=BigInt(prime) || N>=prime) throw Error("increase prime or use CRT");
  const mod=v=>{const r=v%prime; return r<0 ? r+prime : r;};
  const weights=[1,3,5,7,9];
  const parity=Array(N+1).fill(0);
  parity[0]=1;
  for (let k=1;k<=9;++k) for (let i=k;i<=N;++i) parity[i]^=parity[i-k];

  // A node describes an exact prefix of R=B/A for a stream A(x²)+xB(x²).
  // Every compatible history of signs of A is retained; B is then determined.
  const nodeCounts=[0,0];
  function language(flatOutput) {
    function makeNode(r,ghost,history) {
      ++nodeCounts[flatOutput?1:0];
      return {r,ghost,history,options:null,even:0};
    }
    const root=makeNode([],[0],[0]);
    function options(n) {
      if (n.options!==null) return n.options;
      const j=n.r.length, map=new Map();
      n.options=map;
      if (j===0) {
        for (const b of [1,-1]) map.set(mod(b),{r:mod(b),history:[0],child:null});
        return map;
      }
      // xF'/F for F=1+xR(x²). A common even unit changes only even ghosts.
      for (let t=0;t<j;++t)
        n.even=mod(n.even-n.r[t]*n.ghost[2*j-2*t-1]);
      let drift=0;
      for (let t=0;t<j;++t) drift=mod(drift-n.r[t]*(t===0?n.even:n.ghost[2*j-2*t]));
      const ea=flatOutput?parity[2*j]:1, eb=flatOutput?parity[2*j+1]:1;
      for (const mask of n.history) {
        let sum=0;
        for (let t=1;t<j;++t) {
          const i=j-t;
          if (flatOutput && !parity[2*i]) continue;
          const neg=typeof mask==="bigint" ? Number((mask>>BigInt(i))&1n) : (mask>>>i)&1;
          sum+=neg ? -n.r[t] : n.r[t];
        }
        for (let a=-ea;a<=ea;a+=2) for (let b=-eb;b<=eb;b+=2) {
          const r=mod(b-n.r[0]*a-sum);
          const g=mod((2*j+1)*r+drift);
          let edge=map.get(g);
          if (!edge) { edge={r,history:[],child:null}; map.set(g,edge); }
          const next=j<31 ? mask+(a<0?2**j:0) :
            BigInt(mask)+(a<0?1n<<BigInt(j):0n);
          edge.history.push(next);
        }
      }
      return map;
    }
    function child(n,g,e) {
      if (!e.child) e.child=makeNode([...n.r,e.r],
        n.r.length?[...n.ghost,n.even,g]:[0,g],e.history);
      return e.child;
    }
    return {root,options,child};
  }
  const dense=language(false), sparse=language(true);
  const rows=weights.map(()=>dense.root);
  let output=sparse.root, visits=0, anchors=0, stopped=false, example=null;
  const counts=Array((N+1)/2).fill(0);
  function signs(n,flat,last) {
    const mask=BigInt(n.history[0]), a=[], b=[];
    for (let j=0;j<n.r.length;++j) {
      a[j]=(flat && !parity[2*j])?0:((mask>>BigInt(j))&1n)?-1:1;
      let v=0;
      for (let t=0;t<=j;++t) v+=n.r[t]*a[j-t];
      v=mod(v); b[j]=v===prime-1?-1:v;
      if (Math.abs(b[j])!==(flat?parity[2*j+1]:1)) throw Error("bad lift");
    }
    return Array.from({length:last+1},(_,j)=>
      j%2 ? b[(j-1)/2] : (a[j/2]===undefined ? 1 : a[j/2]));
  }
  function witness() {
    const odds=weights.map((k,i)=>signs(rows[i],false,Math.floor(N/k)));
    const c=signs(output,true,N);
    let q=Array(N+1).fill(0n); q[0]=1n;
    for (let i=0;i<weights.length;++i) {
      const next=Array(N+1).fill(0n), k=weights[i];
      for (let j=0;j<odds[i].length;++j)
        for (let t=k*j;t<=N;++t) next[t]+=BigInt(odds[i][j])*q[t-k*j];
      q=next;
    }
    const g=[];
    for (let j=0;2*j<=N;++j) {
      let a=BigInt(c[2*j]), b=0n;
      for (let t=1;t<=j;++t) a-=q[2*t]*g[j-t];
      g.push(a);
      for (let t=0;t<=j;++t) b+=q[2*t+1]*g[j-t];
      if (b!==BigInt(c[2*j+1])) throw Error("integer determinant failed");
    }
    return {oddRows:odds,flat:c,evenMultiplier:g.map(String)};
  }
  function visit(m) {
    if (m>N) {
      if (control.onTerminal) {
        const lifts = [...rows, output].map((node, i) => {
          const last = i === 5 ? N : Math.floor(N / weights[i]);
          const histories = node.history.map(mask =>
            signs({ ...node, history: [mask] }, i === 5, last));
          if (last === 0 || last % 2 === 1) return histories;
          return histories.flatMap(row => [row, [...row.slice(0, -1), -1]]);
        });
        if (control.onTerminal(lifts)) stopped=true;
      } else if (!example) example=witness();
      return;
    }
    const oldFirst=rows[0], oldOut=output;
    const firstOpts=dense.options(oldFirst), outOpts=sparse.options(oldOut);
    const active=[];
    for (let i=1;i<5;++i) if (m%weights[i]===0) active.push(i);
    function combine(i,sum) {
      if (stopped) return;
      if (i<active.length) {
        const k=active[i], old=rows[k];
        for (const [g,e] of dense.options(old)) {
          rows[k]=dense.child(old,g,e);
          combine(i+1,mod(sum+weights[k]*g));
          if (stopped) break;
        }
        rows[k]=old; return;
      }
      const fromOutput=outOpts.size<=firstOpts.size;
      for (const [v,e] of (fromOutput?outOpts:firstOpts)) {
        const go=fromOutput?v:mod(sum+v), gi=mod(go-sum);
        if (m===1 && gi!==1) continue; // Substitute x -> -x.
        const ei=fromOutput?firstOpts.get(gi):e, eo=fromOutput?e:outOpts.get(go);
        if (!ei || !eo) continue;
        if (control.guide && m<=control.through) {
          const wanted=control.guide;
          if (ei.r!==wanted[0][oldFirst.r.length] || eo.r!==wanted[5][oldOut.r.length] ||
              active.some(i=>rows[i].r.at(-1)!==wanted[i][rows[i].r.length-1])) continue;
        }
        if (m===anchor && anchors++%parts!==shard) continue;
        rows[0]=dense.child(oldFirst,gi,ei); output=sparse.child(oldOut,go,eo);
        ++counts[(m-1)/2]; ++visits;
        if (!Number.isSafeInteger(visits)) throw Error("count overflow");
        if (limit && visits>=limit) { stopped=true; break; }
        visit(m+2);
        if (stopped) break;
      }
      rows[0]=oldFirst; output=oldOut;
    }
    combine(0,0);
  }
  visit(1);
  return {N,prime,H:String(multiplicity[N]),shard,parts,anchor,anchors,limit,
    complete:!stopped,visits,counts,nodeCounts,example};
}
if (typeof module!=="undefined") module.exports={projectedSearch};
if (typeof require!=="undefined" && require.main===module) {
  const z=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(projectedSearch(...z)));
}
