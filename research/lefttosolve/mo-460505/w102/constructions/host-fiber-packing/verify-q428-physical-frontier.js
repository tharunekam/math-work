'use strict';
// Exact signed affine frontier for the two published Q428 section representatives.
const crypto=require('crypto'),fs=require('fs');
const assert=(b,m='invariant')=>{if(!b)throw Error(m);};
const N=729, pw=[1,3,9,27,81,243];
const V=Array.from({length:N},(_,n)=>pw.map(p=>Math.floor(n/p)%3));
const enc=v=>v.reduce((s,x,i)=>s+x*pw[i],0), neg=V.map(v=>enc(v.map(x=>(3-x)%3))),pr=neg.map((v,i)=>Math.min(v,i));
const tab=new Uint16Array(N*N);
for(let i=0;i<N;i++)for(let j=0;j<N;j++)tab[i*N+j]=enc(V[i].map((v,k)=>(v+V[j][k])%3));
const ap=(a,b)=>tab[a*N+b], sub=(a,b)=>ap(a,neg[b]), ep=(a,b)=>[pr[ap(a,b)],pr[sub(a,b)]];
const line=(a,b)=>[...new Set([0,a,neg[a]].flatMap(x=>[0,b,neg[b]].map(y=>ap(x,y))))].sort((a,b)=>a-b);
const cell=(r,D)=>D.map(d=>ap(r,d));
const pair=(a,b)=>a<b?[a,b]:[b,a], key=(a,b)=>Math.min(a,b)*N+Math.max(a,b), decode=k=>[Math.floor(k/N),k%N];
const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
const allpairs=S=>S.flatMap((a,i)=>S.slice(i+1).map(b=>[a,b]));
const hash=x=>crypto.createHash('sha256').update(JSON.stringify(x)).digest('hex');
const reps=[[396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,299],[396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,388]];
for(let idx=0;idx<2;idx++){
 const p=reps[idx], A=p.slice(0,4), y=p[13], T=p.slice(14), K=[...A,...T], S=[...A,y,...p.slice(4,13),...T], SS=new Set(S), KS=new Set(K);
 assert(SS.size===19&&allpairs(S).every(([a,b])=>ep(a,b).every(x=>!SS.has(x))));
 const H=[[0,1,4,5],[2,3,6,14],[0,2,7,8],[1,3,9,15],[0,3,10,11],[1,2,12,16]].map(h=>h.map(i=>p[i]));
 const X=new Set(), used=new Set();
 for(const h of H){const [a,b,c]=h,P=new Set([0,c,neg[c]].flatMap(z=>cell(z,line(a,b))).map(x=>pr[x]).filter(Boolean));assert(P.size===13&&h.every(x=>P.has(x)));
   for(const x of P)if(!h.includes(x)){assert(!SS.has(x)&&!X.has(x));X.add(x);}
   for(const [u,v] of allpairs(h))used.add(key(u,v));}
 const labels=[];A.forEach((a,i)=>S.slice(4).forEach(b=>{if(!used.has(key(a,b)))labels.push([i,a,b]);}));
 for(const [a,b] of allpairs(T))labels.push([4,a,b]);for(const b of T.slice(3))labels.push([4,y,b]);
 for(const [,a,b] of labels)for(const x of ep(a,b)){assert(x&&!SS.has(x)&&!X.has(x));X.add(x);}
 assert(labels.length===48&&X.size===150);const labelMap=new Map(labels.map(([,a,b],i)=>[key(a,b),i]));
 const F=new Set([0,...S,...S.map(s=>neg[s])]);
 const E=[],M=new Map();
 for(let r=1;r<N;r++)if(!SS.has(pr[r])&&!X.has(pr[r])){
  const m=new Map();for(const s of K){m.set(ap(r,s),s);m.set(sub(r,s),s);}assert(m.size===18);
  if([...m.keys()].some(x=>F.has(x)))continue;E.push(r);M.set(r,m);}
 const ES=new Set(E),edge=new Set(),forced=new Map();
 for(const [r,t] of allpairs(E)){
  if(t===neg[r]||SS.has(pr[sub(r,t)])||KS.has(pr[ap(r,t)]))continue;
  const mr=M.get(r),mt=M.get(t);if(mr.has(t)||mt.has(r))continue;
  const c=new Set();for(const [x,a] of mr)if(mt.has(x)){const b=mt.get(x);assert(a!==b);c.add(key(a,b));}
  if(c.size){if(c.size!==1)continue;const k=[...c][0],i=labelMap.get(k);if(i===undefined)continue;const [a,b]=decode(k),C=cell(r,line(a,b));
    if(C.some(x=>F.has(x)))continue;assert(C.includes(t));forced.set(key(r,t),i);}
  edge.add(key(r,t));}
 const goodCell=(C,P,I)=>!C.some(x=>F.has(x)||P.some(r=>M.get(r).has(x)&&!I.includes(M.get(r).get(x))));
 const cosets=function*(D){const done=new Uint8Array(N);for(let r=0;r<N;r++)if(!done[r]){const C=cell(r,D);for(const z of C)done[z]=1;yield C;}};
 // Independently enumerate each whole affine coset, not the signed displacement formula.
 const opts=labels.map(([,a,b],i)=>{const out=[];for(const C of cosets(line(a,b)))if(!C.some(x=>F.has(x))){
  const P=C.filter(r=>ES.has(r)).sort((a,b)=>a-b);for(const [r,t] of allpairs(P)){
    const k=key(r,t),d=sub(r,t);if(d===a||d===neg[a]||d===b||d===neg[b])continue;
    if(!edge.has(k)||(forced.has(k)&&forced.get(k)!==i)||!goodCell(C,[r,t],[a,b]))continue;out.push([r,t]);}}
  return out.sort(cmp);});
 for(const [k,i] of forced)assert(opts[i].some(([r,t])=>key(r,t)===k));
 // Each one-inside host is an affine coset of a two-space containing b.
 // Enumerate all such spaces and cosets; accept quadrangles with r+t+u=+/-b.
 const tripleLabels=T.slice(0,3),triples=tripleLabels.map(b=>{const out=[],seen=new Set();
  for(let d=1;d<N;d++)if(d===pr[d]&&d!==b){const D=line(b,d),dk=D.join(',');if(seen.has(dk))continue;seen.add(dk);assert(D.length===9);
    for(const C of cosets(D))if(!C.some(x=>F.has(x))){const P=C.filter(r=>ES.has(r)).sort((a,b)=>a-b);
      for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)for(let k=j+1;k<P.length;k++){
        const R=[P[i],P[j],P[k]],sum=ap(ap(R[0],R[1]),R[2]);if(sum!==b&&sum!==neg[b])continue;
        if(allpairs(R).some(([r,t])=>!edge.has(key(r,t))||forced.has(key(r,t)))||!goodCell(C,R,[b]))continue;out.push(R);}}}
  assert(seen.size===121);out.sort(cmp);assert(new Set(out.map(x=>x.join(','))).size===out.length);return out;});
 // Same-label support filter is necessary; check it does not remove another point.
 for(const s of K){const C=new Set();labels.forEach(([,a,b],i)=>{if(a===s||b===s)opts[i].flat().forEach(r=>C.add(r));});if(tripleLabels.includes(s))triples[tripleLabels.indexOf(s)].flat().forEach(r=>C.add(r));assert(E.every(r=>C.has(r)));}
 const graph=[...edge].sort((a,b)=>a-b).map(decode), force=[...forced].sort((a,b)=>a[0]-b[0]).map(([k,i])=>[...decode(k),...pair(labels[i][1],labels[i][2])]);
 const data={row:idx,candidates:E,edges:graph,forced:force,labels,options:opts,triple_labels:tripleLabels,triple_options:triples};
 fs.writeFileSync(`independent-frontier-${idx}.json`,JSON.stringify(data));
 console.log(JSON.stringify({row:idx,candidates:E.length,projective:new Set(E.map(r=>pr[r])).size,edges:edge.size,forced:forced.size,pairOptions:opts.reduce((n,x)=>n+x.length,0),pairMin:Math.min(...opts.map(x=>x.length)),tripleOptions:triples.map(x=>x.length),sha256:hash(data)}));
 // Zero-inside hosts: affine quadrangles have a unique opposite-pair equal sum.
 const groups=Array.from({length:N},()=>[]);for(const [r,t] of graph)if(!forced.has(key(r,t)))groups[ap(r,t)].push([r,t]);
 const quads=[];
 for(const g of groups)for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){
   const R=[...g[i],...g[j]].sort((a,b)=>a-b);if(new Set(R).size!==4)continue;
   if(allpairs(R).some(([r,t])=>!edge.has(key(r,t))||forced.has(key(r,t))))continue;
   const D=line(sub(R[1],R[0]),sub(R[2],R[0])),C=cell(R[0],D);assert(D.length===9&&R.every(r=>C.includes(r)));
   if(!goodCell(C,R,[]))continue;quads.push(R);}
 quads.sort(cmp);assert(new Set(quads.map(x=>x.join(','))).size===quads.length);
 fs.writeFileSync(`zero-inside-${idx}.json`,JSON.stringify(quads));
 console.log(JSON.stringify({row:idx,zeroInsideOptions:quads.length,zeroInsideSupport:new Set(quads.flat()).size,sha256:hash(quads)}));
}
