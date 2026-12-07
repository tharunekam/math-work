function runPowerCircle() {
  // Real Laurent coefficients; complex conjugation of t on the unit circle is t^-1.
  const clean = (m) => [...m].filter(([,v])=>v!==0).sort(([a],[b])=>a-b);
  const combine = (terms) => {
    const m=new Map();
    for (const [i,c] of terms) m.set(i,(m.get(i)||0)+c);
    return clean(m);
  };
  const sub=(p,q)=>combine([...p,...q.map(([i,c])=>[i,-c])]);
  const adj=p=>p.map(([i,c])=>[-i,c]);
  const times=(p,q)=>combine(p.flatMap(([i,c])=>q.map(([j,d])=>[i+j,c*d])));
  const root=k=>[[k,1]];
  const shift=(p,k)=>p.map(([i,c])=>[i+k,c]);
  const key=p=>JSON.stringify(combine(p));
  const distance=(p,q)=>{const w=sub(p,q); return key(times(w,adj(w)));};
  const orbit=p=>{const standard=v=>{const a=combine(v);return key(shift(a,-a[0][0]));};
    return [standard(p),standard(adj(p))].sort()[0];};
  const put=(m,k)=>m.set(k,(m.get(k)||0)+1);
  let configurations=0,pairs=0,rowComparisons=0,offsetComparisons=0,oldHits=0,maxShared=0,maxOld=0;
  for(let j=5;j<=24;j++) for(let trial=0;trial<8;trial++) {
    const exps=Array.from({length:j},(_,i)=>i+(trial%3)*Math.floor(i/3)+Math.floor((i+trial%2)/5));
    const B=exps.map(root), L=new Set();
    for(let i=0;i<j;i++)for(let k=0;k<i;k++)L.add(distance(B[i],B[k]));
    if(L.size<j-1)throw Error('signed differences');
    const candidates=[root(0),[[-1,1],[1,1]],[[0,1],[1,1]],[[0,2]],[[0,-1]],[[0,1],[trial+2,-1]],
      [[-2,-1],[0,1],[3,1]],[[0,1],[2,-2]],[[-1,-2],[0,1]],[[0,1],[2,1],[4,1]],[[0,-2],[1,-1]]];
    const selected=new Map();
    for(const p of candidates)if(!selected.has(orbit(p))) selected.set(orbit(p),p);
    const G=[...selected.values()], A=new Map(B.map(p=>[key(p),p]));
    for(let a=1;a<G.length;a++)for(let k=0;k<1+(a+trial)%4;k++){
      const p=shift((a+k)%2?G[a]:adj(G[a]),k*(1+trial%3)-2);
      A.set(key(p),p);
    }
    if(trial%2) A.set(key([]),[]);
    const V=[...A.values()], n=V.length, freq=new Map();
    for(let a=0;a<n;a++)for(let b=0;b<a;b++)put(freq,distance(V[a],V[b]));
    const D=freq.size,R=[...freq.values()].filter(v=>v<=n).length;
    const g=new Set(V.filter(v=>v.length).map(orbit)).size;
    if(L.size>R+(g-1)*(4*g+1)||j*j*g>(D+1)*(2*j+8*(g-1))||D>=R+Math.floor(n/2))
      throw Error('physical counts');
    const rows=G.map(p=>{const m=new Map();for(const x of B)put(m,distance(p,x));return m;});
    for(let a=0;a<G.length;a++)for(let b=0;b<a;b++){
      let shared=0;for(const [d,v] of rows[a]) shared+=v*(rows[b].get(d)||0);
      const equal=distance(G[a],[])===distance(G[b],[]);
      if(shared>(equal?0:8))throw Error('observer intersection');
      maxShared=Math.max(maxShared,shared);rowComparisons++;
    }
    for(let a=0;a<G.length;a++)for(let b=0;b<=a;b++){
      if(distance(G[a],[])===key(root(0))&&distance(G[b],[])===key(root(0)))continue;
      for(const q of [G[b],adj(G[b])]){
        const hits=new Set();
        for(let k=-2*j;k<=2*j;k++){const d=distance(G[a],shift(q,k));if(L.has(d))hits.add(d);}
        if(hits.size>(a===b&&q===G[b]?1:4))throw Error('old-label overlap');
        oldHits+=hits.size;maxOld=Math.max(maxOld,hits.size);offsetComparisons++;
      }
    }
    pairs+=n*(n-1)/2;configurations++;
  }
  return {method:'exact integer Laurent polynomials with t transcendental on the unit circle',
    configurations,pairs,rowComparisons,offsetComparisons,oldHits,maxShared,maxOld};
}
console.log(JSON.stringify(runPowerCircle(),null,2));
