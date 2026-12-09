// Exact finite checks for FourTradeUniversalRank.md; not a Lean certificate.
function verify(){
  const C={donors:0,tripleLabels:0,fourWords:0,fourEqualities:0,exactRankChecks:0,universalLabelChecks:0,sixLabelChecks:0,fibreChecks:0,fibreTranslationChecks:0,graphChecks:0,graphEdges:0,properEightTrades:0,independentChecks:0,shortestPaths:0,integralExpressions:0,dyadicGenerators:0,expansionChecks:0};
  const ok=(b,m)=>{if(!b)throw Error(m)};
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
  function primitive(a){let g=0n;for(const x of a)g=gcd(g,x);return g?a.map(x=>x/g):a}
  function dot(a,b){let z=0n;for(let i=0;i<a.length;i++)z+=a[i]*b[i];return z}
  function sub(a,b){return a.map((x,i)=>x-b[i])}
  function unit(n,i){return Array.from({length:n},(_,j)=>BigInt(j===i))}
  function echelon(n){let rows=[];return {rows,add(a){let v=a.slice();for(const {p,b} of rows){if(v[p]){const c=v[p];v=primitive(v.map((x,i)=>b[p]*x-c*b[i]))}}let p=v.findIndex(x=>x!==0n);if(p<0)return false;v=primitive(v);if(v[p]<0n)v=v.map(x=>-x);rows.push({p,b:v});rows.sort((a,b)=>a.p-b.p);return true}}}
  function words(n,h,fn,strict=false){let x=[];function go(k){if(x.length===h){fn(x.slice());return}for(let i=k;i<n;i++){x.push(i);go(i+(strict?1:0));x.pop()}}go(0)}
  function multiplicity(n,w){let v=Array(n).fill(0n);for(const i of w)v[i]++;return v}
  const sum=(a,w)=>w.reduce((z,i)=>z+a[i],0n);
  function b3(a){let s=new Set;words(a.length,3,w=>{let t=sum(a,w).toString();ok(!s.has(t),"not B3");s.add(t);C.tripleLabels++});return s}
  function chart(p){let b=BigInt(4*p);return Array.from({length:p},(_,i)=>BigInt(i)+b*BigInt(i*i%p)+b*b*BigInt(i*i*i%p)).sort((a,b)=>a<b?-1:1)}
  let donors=[ [0n,1n,7n,31n], [1n,10n,100n,1000n,10000n,100000n,1000000n,1110889n], ...[5,7,11,13,17,19].map(chart)];
  for(const a of donors){
    const n=a.length;C.donors++;const T=b3(a),B=echelon(n),four=new Map;
    words(n,4,w=>{const t=sum(a,w).toString();C.fourWords++;const v=multiplicity(n,w);if(four.has(t)){const z=sub(v,four.get(t));ok(dot(z,a)===0n&&z.reduce((a,b)=>a+b,0n)===0n,"invalid row");B.add(z);C.fourEqualities++}else four.set(t,v)});
    const free=Array.from({length:n},(_,i)=>i).filter(i=>!B.rows.some(r=>r.p===i));
    const dual=free.map(i=>{let x=unit(n,i);for(const {p,b} of B.rows.slice().reverse()){const z=dot(b,x);x=x.map(y=>y*b[p]);x[p]-=z;x=primitive(x)}for(const {b} of B.rows)ok(dot(b,x)===0n,"nullspace error");return x});
    const V=Array.from({length:n},(_,i)=>dual.map(x=>x[i]));
    function lift(w){return dual.map(x=>sum(x,w))}
    function labels(h){let byT=new Map, all=new Set;words(n,h,w=>{let t=sum(a,w).toString(),k=lift(w).join(",");if(!byT.has(t))byT.set(t,new Set);byT.get(t).add(k);all.add(k);C.universalLabelChecks++});return {byT,all}}
    const X=labels(3),Y=labels(4);ok(X.all.size===T.size&&Y.all.size===four.size,"lift equalities");for(const s of Y.byT.values())ok(s.size===1,"four fibre");C.exactRankChecks++;
    const Knum=BigInt(four.size),Kden=BigInt(T.size);ok(BigInt(free.length)*Kden**6n<=2n*Knum**6n-Kden**6n,"rank bound");
    if(n<=13){const Z=labels(6);C.sixLabelChecks+=Z.all.size;ok(BigInt(Z.all.size)*Kden**6n<=Knum**6n*BigInt(T.size),"six growth");ok(2n*BigInt(Z.all.size)>=BigInt(free.length+1)*BigInt(T.size),"dimension bound");const H=labels(5);for(const [t,f] of H.byT){ok(BigInt(f.size)*Kden**8n<=Knum**8n,"fibre bound");C.fibreChecks++;if(f.size>1){const sums=new Set;for(const u of f)for(const v of X.all){let z=u.split(",").map(BigInt).map((x,i)=>x+BigInt(v.split(",")[i])).join(",");ok(!sums.has(z),"fibre translates overlap");sums.add(z);C.fibreTranslationChecks++}}}}
    function graph(P,Q){if(P.length<3||!Q.length)return {roots:Q.slice(),edges:[]};const old=new Map;words(P.length,3,w=>{let z=w.map(i=>P[i]);old.set(sum(a,z).toString(),z)},true);const adj=new Map(Q.map(i=>[i,[]]));const edges=[];
      for(let u=0;u<Q.length;u++)for(let v=u+1;v<Q.length;v++){let i=Q[u],j=Q[v],edge=null;for(const [t,x] of old){const y=old.get((BigInt(t)+a[i]-a[j]).toString());if(y){ok(new Set([...x,...y,i,j]).size===8,"not proper");ok(a[i]+sum(a,x)===a[j]+sum(a,y),"edge identity");let z=sub(multiplicity(n,[i,...x]),multiplicity(n,[j,...y]));for(const d of dual)ok(dot(d,z)===0n,"edge not in quotient");edge={i,j,x,y};break}}
      if(edge){adj.get(i).push({to:j,fromOld:edge.x,toOld:edge.y});adj.get(j).push({to:i,fromOld:edge.y,toOld:edge.x});edges.push(edge);C.graphEdges++;C.properEightTrades++}}
      const L=a[Q[Q.length-1]]-a[Q[0]]+3n*(a[P[P.length-1]]-a[P[0]])+1n;
      const alphaBound=L/BigInt(old.size);
      let alpha=0;
      if(Q.length<=12){for(let mask=1;mask<1<<Q.length;mask++){let I=Q.filter((_,i)=>mask>>i&1);if(I.every(i=>adj.get(i).every(e=>!I.includes(e.to)))){ok(BigInt(I.length)<=alphaBound,"independence bound");alpha=Math.max(alpha,I.length);C.independentChecks++}}}
      const seen=new Set,roots=[],expr=new Map;for(const r of Q){if(seen.has(r))continue;roots.push(r);seen.add(r);expr.set(r,unit(n,r));let queue=[r],dist=new Map([[r,0]]);for(let k=0;k<queue.length;k++){let i=queue[k];for(const e of adj.get(i)){let j=e.to;if(seen.has(j))continue;seen.add(j);queue.push(j);let d=dist.get(i)+1;dist.set(j,d);ok(BigInt(d)<=2n*alphaBound-1n,"shortest path bound");if(alpha)ok(d<=2*alpha-1,"exact alpha path bound");C.shortestPaths++;let x=expr.get(i).slice();for(const u of e.fromOld)x[u]++;for(const u of e.toOld)x[u]--;expr.set(j,x);ok(dot(x,a)===a[j],"expression evaluation");for(const d of dual)ok(dot(x,d)===d[j],"integral expression quotient");ok(x.every((v,i)=>!v||i===r||P.includes(i)),"non-root target in expression");C.integralExpressions++}}}
      ok(BigInt(roots.length)<=alphaBound,"component bound");C.graphChecks++;return {roots,edges}
    }
    for(let m=3;m<n;m++){graph(Array.from({length:m},(_,i)=>i),Array.from({length:n-m},(_,i)=>i+m))}
    if(n===8&&a[0]===1n){const g=graph([0,1,2,3,4,5],[6,7]);ok(g.edges.length===1,"planted graph missing")}
    let roots=[0,1,2].filter(i=>i<n);
    for(let m=3;m<n;m*=2){let g=graph(Array.from({length:m},(_,i)=>i),Array.from({length:Math.min(m,n-m)},(_,i)=>i+m));roots.push(...g.roots)}
    const R=echelon(n);for(const i of roots)R.add(unit(n,i));for(const {b} of B.rows)R.add(b);ok(R.rows.length===n,"dyadic root generation rational check");C.dyadicGenerators++;
  }
  // Exact finite check of the minimal-expansion inequality, including torsion.
  let seed=7241;function rand(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m}
  for(let z=0;z<100;z++){let p=5+rand(9);const X=Array.from({length:p},(_,i)=>i).filter(()=>rand(3)>0),Y=Array.from({length:p},(_,i)=>i).filter(()=>rand(3)>0),Z=Array.from({length:p},(_,i)=>i).filter(()=>rand(3)>0);if(!X.length||!Y.length)continue;const plus=(a,b)=>[...new Set(a.flatMap(x=>b.map(y=>(x+y)%p)))];let best=X, k=plus(X,Y).length;for(let mask=1;mask<1<<X.length;mask++){let s=X.filter((_,i)=>mask>>i&1),r=plus(s,Y).length;if(r*best.length<k*s.length){best=s;k=r}}ok(plus(plus(Z,best),Y).length*best.length<=k*plus(Z,best).length,"minimal expansion");C.expansionChecks++}
  return C
}
console.log(JSON.stringify(verify(),null,2));
