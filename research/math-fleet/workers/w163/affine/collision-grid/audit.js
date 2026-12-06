"use strict";
function audit() {
  let seed=1632606;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
  const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
  function triples(a){const out=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)out.push([a[i],a[j],a[k]]);return out}
  const edge=(x,y)=>x<y?`${x},${y}`:`${y},${x}`;
  const line=(x,y,z)=>[x^y,x^z,y^z].sort((a,b)=>a-b).join(",");
  function randomTemplate(n,compatible){
    const t=new Map(),f=Array.from({length:n},()=>rnd(2));f[0]=0;
    for(const [x,y,z] of triples(Array.from({length:n},(_,i)=>i))) {
      const l=line(x,y,z);if(!t.has(l))t.set(l,compatible?(f[x^y]^f[x^z]^f[y^z]):rnd(2));
    }return (x,y,z)=>x===y||x===z||y===z?0:t.get(line(x,y,z));
  }
  const stats={templateCases:0,arbitraryCases:0,arbitraryInconsistent:0,collisionCases:0,aperiodicCollisionCases:0,equations:0,faceChecks:0};
  const check=(c,m)=>{if(!c)throw Error(m)};
  function primitive(A,t){const o=A[0];return (x,y)=>t(o,x,y)}
  function isGood(A,t){const a=primitive(A,t);return triples(A).every(([x,y,z])=>(a(x,y)^a(y,z)^a(z,x))===t(x,y,z))}
  function arbitrary(A){const m=new Map(pairs(A).map(([x,y])=>[edge(x,y),rnd(2)]));return(x,y)=>x===y?0:m.get(edge(x,y))}
  function test(A,B,alpha,beta,t,n) {
    const P=A.flatMap(a=>B.map(b=>[a,b])), ids=new Map(P.map(([a,b],i)=>[`${a},${b}`,i]));
    const S=new Map();P.forEach(([a,b],i)=>{if(!S.has(a^b))S.set(a^b,i)});
    const offsets=P.map(([a,b])=>{const [c,d]=P[S.get(a^b)];return alpha(a,c)^beta(b,d)});
    let constructive=true;
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){const [a,b]=P[i],[c,d]=P[j];if((a^b)===(c^d)&&((offsets[i]^offsets[j])!==(alpha(a,c)^beta(b,d))))constructive=false}
    const E=new Map(), rows=[], graph=new Map();
    function add(a,b,c,d,k) {
      const i=ids.get(`${a},${b}`),j=ids.get(`${c},${d}`),key=edge(a^b,c^d);
      if(!E.has(key))E.set(key,E.size);
      const g=offsets[i]^offsets[j]^k;
      if(graph.has(key)&&graph.get(key)!==g)constructive=false;
      graph.set(key,g);rows.push([i,j,E.get(key),k]);
    }
    for(const [a,c] of pairs(A))for(const b of B)add(a,b,c,b,alpha(a,c));
    for(const a of A)for(const [b,d] of pairs(B))add(a,b,a,d,beta(b,d));
    check(2*E.size>=S.size*(A.length+B.length-1)-P.length,"degree lower bound");
    const degrees=new Map([...S.keys()].map(s=>[s,0]));
    for(const k of E.keys()){const [u,v]=k.split(",").map(Number);degrees.set(u,degrees.get(u)+1);degrees.set(v,degrees.get(v)+1)}
    const count=new Map([...S.keys()].map(s=>[s,0]));
    for(const [a,b] of P)count.set(a^b,count.get(a^b)+1);
    for(const [s,d] of degrees)check(d>=A.length+B.length-count.get(s)-1,"pointwise degree bound");
    const nv=P.length+E.size,piv=new Map();let consistent=true;
    for(const [i,j,g,k] of rows){
      let x=(1n<<BigInt(i))^(1n<<BigInt(j))^(1n<<BigInt(P.length+g)),rhs=k;
      while(x){const p=x&-x;if(!piv.has(p)){piv.set(p,[x,rhs]);break}const [z,h]=piv.get(p);x^=z;rhs^=h}
      if(!x&&rhs)consistent=false;
    }
    check(consistent===constructive,"constructive criterion disagrees");
    if(consistent)check(nv-piv.size===S.size,"dimension disagrees");
    if(t){
      check(consistent,"actual template unexpectedly inconsistent");stats.templateCases++;
      if(S.size<P.length){stats.collisionCases++;const hasPeriod=Array.from({length:n-1},(_,i)=>i+1).some(h=>A.every(x=>A.includes(x^h))&&B.every(x=>B.includes(x^h)));if(!hasPeriod)stats.aperiodicCollisionCases++}
      const X=A.concat(B.map(b=>b+n));
      function face(a,b,c){if((a<n)===(b<n)&&(b<n)===(c<n))return t(a%n,b%n,c%n);
        const lower=[a,b,c].filter(x=>x<n),upper=[a,b,c].filter(x=>x>=n).map(x=>x-n);
        return lower.length===2?graph.get(edge(lower[0]^upper[0],lower[1]^upper[0])):graph.get(edge(upper[0]^lower[0],upper[1]^lower[0]));
      }
      for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++)for(let k=j+1;k<X.length;k++)for(let l=k+1;l<X.length;l++){const a=X[i],b=X[j],c=X[k],d=X[l];check((face(a,b,c)^face(a,b,d)^face(a,c,d)^face(b,c,d))===0,"direct tetrahedron");stats.faceChecks++}
    }else{stats.arbitraryCases++;if(!consistent)stats.arbitraryInconsistent++}
    stats.equations+=rows.length;
  }
  const subset=(n,k)=>{const a=Array.from({length:n},(_,i)=>i);for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k).sort((a,b)=>a-b)};
  for(let word=0;word<128;word++){
    const n=8,L=[...new Set(triples(Array.from({length:n},(_,i)=>i)).map(([a,b,c])=>line(a,b,c)))].sort();
    const t=(a,b,c)=>a===b||b===c||a===c?0:(word>>L.indexOf(line(a,b,c)))&1;
    const good=[];for(let mask=1;mask<256;mask++){const A=Array.from({length:n},(_,i)=>i).filter(x=>(mask>>x)&1);if(isGood(A,t))good.push(A)}
    for(let i=0;i<32;i++){const A=good[rnd(good.length)],B=good[rnd(good.length)];test(A,B,primitive(A,t),primitive(B,t),t,n)}
  }
  for(let i=0;i<240;i++){
    const n=i<180?16:32,t=randomTemplate(n,true),A=subset(n,1+rnd(10)),B=subset(n,1+rnd(10));test(A,B,primitive(A,t),primitive(B,t),t,n);
  }
  for(let i=0;i<480;i++){const n=16,A=subset(n,1+rnd(8)),B=subset(n,1+rnd(8));test(A,B,arbitrary(A),arbitrary(B),null,n)}
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
