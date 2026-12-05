function verify(p) {
  const m=x=>(x%p+p)%p,F=Array.from({length:p},(_,i)=>i),squares=new Set(F.map(x=>m(x*x)));
  const chi=x=>{let y=m(x);return y===0?0:squares.has(y)?1:-1;};
  function assert(v,msg){if(!v)throw Error(msg+' for p='+p);}
  let curves=0,models=0,triangleCount=0,shared=0,twistPairs=0;
  for(const g2 of (p===3?F:[0])) for(const g1 of F) for(const g0 of F) {
    if(F.some(x=>m(((x+g2)*x+g1)*x+g0)===0))continue;models++;
    let sumN=0,allShared=0,enhanced=0;const flexN=[];
    for(const t of F) {
      curves++;const k=m(g2-t),c1=m(2*k-t),c2=m(k*k-2*t*k+g1),c3=m(-t*k*k+g1*k-g0);
      const N=1+F.reduce((n,v)=>n+1+chi(1+v*(c1+v*(c2+v*c3))),0);sumN+=N;
      const flex=m(-3*t*t+4*g2*t-4*g1)===0;
      if(flex)flexN.push(N);
      const columns=F.map(u=>{
        const b1=m(u+t*k-g1),d1=m(k*u-g0);
        const disc=F.map(v=>m((t+b1*v)**2-4*(u+d1*v)));
        const roots=F.filter(v=>!disc[v]);if(!b1)roots.push(p);
        return {disc,roots};
      });let sharedPairs=0,triangles=0;
      for(let a=0;a<p;a++)for(let b=a+1;b<p;b++){
        const z=columns[a].roots.filter(x=>columns[b].roots.includes(x));if(!z.length)continue;
        assert(z.length===1,'unique shared rational branch');
        sharedPairs++;
        const mult=F.filter(v=>chi(columns[a].disc[v])>=0&&chi(columns[b].disc[v])>=0).length;
        assert(4*mult>=p-3&&4*mult<=p+13,'two-cover rational bound');
        for(let c=b+1;c<p;c++){
          const w=columns[c].roots.filter(x=>columns[a].roots.includes(x));
          const y=columns[c].roots.filter(x=>columns[b].roots.includes(x));
          if(!w.length||!y.length) continue;
          const [i,j,l]=[z[0],w[0],y[0]];assert(new Set([i,j,l]).size===3&&Math.max(i,j,l)<p,'finite triangle');
          const e=chi((i-j)*(i-l))+chi((j-i)*(j-l))+chi((l-i)*(l-j));
          const hits=F.filter(v=>[a,b,c].every(col=>chi(columns[col].disc[v])>=0)).length;
          assert(4*hits===p+e&&[Math.floor(p/4),Math.ceil(p/4)].includes(hits),'exact triangle formula');
          triangles++;
        }
      }
      assert(2*sharedPairs===N-3,'shared-lag elliptic count');
      assert(6*triangles===(flex?N-3:0),'flex case');
      allShared+=2*sharedPairs;enhanced+=6*triangles;triangleCount+=triangles;shared+=sharedPairs;
    }
    assert(sumN===p*(p+2)&&allShared===p*(p-1),'global elliptic average');
    if(flexN.length===2) {
      const [a,b]=flexN;assert(p!==3,'two flex roots char three');twistPairs++;
      assert(chi(-3)===1?a===b:a+b===2*(p+1),'twisted isogenous point counts');
      if(p%3===2)assert(enhanced===2*(p-2),'exact two-flex census');
    }
  }
  return {p,models,curves,shared,triangleCount,twistPairs};
}
const results=[3,5,7,11,13,17,19,23,29,31].map(verify);
console.log(JSON.stringify(results,null,2));
