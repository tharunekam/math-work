function run(){
 const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t,N=h*t;
 const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>+sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
 const all=x=>Array.from({length:x},(_,i)=>i),endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
 const side=v=>v<h?0:v<n?1:2;
 function col(a,b){let s=side(a),r=side(b);if(s===0&&r===1)return null;
  if(s===0&&r===0)return red(E[a],E[b]);if(s===1&&r===1)return red(W[a-h],W[b-h]);if(s===0&&r===2)return red(E[a],U[b-n]);if(s===1&&r===2)return red(W[a-h],T[b-n]);return red(U[a-n],U[b-n])}
 const uniq=new Map();
 for(let a=0;a<n+U.length;a++)for(let b=a+1;b<n+U.length;b++)for(let c=b+1;c<n+U.length;c++)for(let d=c+1;d<n+U.length;d++){
  const A=[a,b,c,d],es=A.filter(v=>side(v)===0),ws=A.filter(v=>side(v)===1);if(!es.length||!ws.length)continue;
  const colors=new Set();for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const x=col(A[i],A[j]);if(x!==null)colors.add(x)}
  if(colors.size!==1)continue;const k=es.flatMap(e=>ws.map(w=>e*t+w-h)),color=[...colors][0],mask=k.reduce((m,v)=>m|endpointMask(v),0);
  uniq.set(color+":"+k.join(","),{k,c:color,mask});
 }
 const clauses=[...uniq.values()];
 function core(z){const a=clauses.filter(x=>!(x.mask&z));let P=new Set(a.flatMap(x=>x.k));while(true){const live=a.filter(x=>x.k.every(v=>P.has(v))),A=[new Set(),new Set()];for(const x of live)for(const v of x.k)A[x.c].add(v);const Q=new Set([...P].filter(v=>A[0].has(v)&&A[1].has(v)));if(Q.size===P.size)return {P:[...P],a:live};P=Q}}
 function solvePhase(a,units=false){
  const adj=Array.from({length:2*N},()=>[]),rev=Array.from({length:2*N},()=>[]),pairs=[];
  function add(v,w,c){pairs.push([v,w,c]);let p=2*v+c,q=2*w+c;for(const [x,y] of [[p,q^1],[q,p^1]]){adj[x].push(y);rev[y].push(x)}}
  for(const {k,c} of a){for(let i=0;i<k.length;i++)for(let j=i+1;j<k.length;j++)add(k[i],k[j],c^1);if(units&&k.length===1)add(k[0],k[0],c^1)}
  const seen=new Set(),order=[],cc=Array(2*N).fill(-1);let comp=0;
  function dfs(x){seen.add(x);for(const y of adj[x])if(!seen.has(y))dfs(y);order.push(x)}
  function rdfs(x,c){cc[x]=c;for(const y of rev[x])if(cc[y]<0)rdfs(y,c)}
  for(let i=0;i<cc.length;i++)if(!seen.has(i))dfs(i);for(const i of order.reverse())if(cc[i]<0)rdfs(i,comp++);
  if(all(N).some(v=>cc[2*v]===cc[2*v+1]))return null;
  const phase=all(N).map(v=>+(cc[2*v+1]>cc[2*v]));assert(pairs.every(([v,w,c])=>phase[v]!==c||phase[w]!==c),"phase assignment");return phase
 }
 function exact(a){
  function rec(x){while(true){let changed=false,choice=-1,small=Infinity;
    for(const {k,c} of a){if(k.some(v=>x[v]>=0&&x[v]!==c))continue;const free=k.filter(v=>x[v]<0);if(!free.length)return false;
      if(free.length===1){x[free[0]]=c^1;changed=true;break}if(free.length<small){choice=free[0];small=free.length}}
    if(changed)continue;if(choice<0)return true;const y=x.slice();x[choice]=0;y[choice]=1;return rec(x)||rec(y)
  }}
  return rec(Array(N).fill(-1))
 }
 function matching(P){const a=Array.from({length:h},()=>[]),m=Array(t).fill(-1);for(const v of P)a[Math.floor(v/t)].push(v%t);function aug(e,seen){for(const w of a[e])if(!seen.has(w)){seen.add(w);if(m[w]<0||aug(m[w],seen)){m[w]=e;return true}}return false}let z=0;for(let e=0;e<h;e++)if(aug(e,new Set()))z++;return z}
 function horn(a,phase){
  const pos=new Set(),neg=[],rules=[];
  for(const {k,c} of a){const A=k.filter(v=>phase[v]===c),B=k.filter(v=>phase[v]!==c);assert(B.length<=1,"not horn");if(!B.length)neg.push(A);else {rules.push([A,B[0]]);if(!A.length)pos.add(B[0])}}
  let S=new Set(),depth=0,conflict=null;
  while(true){if(neg.some(A=>A.every(v=>S.has(v)))){conflict=depth;break}const Q=new Set(S);for(const [A,b] of rules)if(A.every(v=>S.has(v)))Q.add(b);if(Q.size===S.size)break;S=Q;depth++}
  // Delete all positive unit variables (a min endpoint cover removes at least those).
  assert(a.filter(({k})=>k.every(v=>!pos.has(v))).every(({k,c})=>k.some(v=>(phase[v]^1)!==c)),"seed-free complement failed");
  return {sat:conflict===null,depth:conflict,seeds:pos.size,seedMatching:matching(pos)}
 }
 function shortBipartite(P,a){const adj=Array.from({length:N},()=>[]),p=Array(N).fill(-1);for(const {k} of a)if(k.length===2){adj[k[0]].push(k[1]);adj[k[1]].push(k[0])}for(const v of P)if(p[v]<0){p[v]=0;const q=[v];for(let i=0;i<q.length;i++)for(const w of adj[q[i]]){if(p[w]<0){p[w]=p[q[i]]^1;q.push(w)}else if(p[w]===p[q[i]])return false}}return true}
 let rng=5427;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}
 function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
 const full=(1<<n)-1,counts={empty:0,nonempty:0,phase_sat:0,phase_unsat:0,horn_sat:0,horn_unsat:0,horn_with_long:0,horn_nonbipartite_short:0,phase_units_sat:0,strong_phase_false_negative:0,short_sat_full_unsat:0},hist={},examples=[];
 for(let i=0;i<1500;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),z=full^([...es,...ws.map(w=>h+w)].reduce((m,v)=>m|(1<<v),0)),{P,a}=core(z);const truth=exact(clauses.filter(x=>!(x.mask&z)));
  if(!P.length){counts.empty++;assert(truth,"empty core");continue}counts.nonempty++;assert(truth===exact(a),"full peel equivalence");
  const phase=solvePhase(a),units=solvePhase(a,true);if(units){counts.phase_units_sat++;assert(truth,"unit phase must imply full SAT")}else if(truth)counts.strong_phase_false_negative++;
  if(exact(a.filter(x=>x.k.length<=2))&&!truth)counts.short_sat_full_unsat++;
  if(!phase){counts.phase_unsat++;continue}counts.phase_sat++;const H=horn(a,phase);assert(H.sat===truth,"Horn closure mismatch");
  if(H.sat)counts.horn_sat++;else {counts.horn_unsat++;hist[H.depth]=(hist[H.depth]||0)+1}
  if(a.some(x=>x.k.length>2)){counts.horn_with_long++;if(examples.length<5)examples.push({old:es.map(e=>E[e]),new:ws.map(w=>W[w]),clauses:a.length,...H})}
  if(!shortBipartite(P,a))counts.horn_nonbipartite_short++;
 }
 const histWidths={};for(const {k} of clauses)histWidths[k.length]=(histWidths[k.length]||0)+1;
 const big=core(0);
 return {cases:1500,full_clause_widths:histWidths,untrimmed_phase_sat:!!solvePhase(big.a),counts,conflict_depth_hist:hist,examples}
}
console.log(JSON.stringify(run(), null, 2));
