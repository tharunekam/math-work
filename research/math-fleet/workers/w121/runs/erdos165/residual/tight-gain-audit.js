// Exact finite independent audit, Node.js: node tight-gain-audit.js
function audit(){
  const out={orientationFans:0,optimalPunctures:0,refinementComparisons:0,forcedOrientationComparisons:0,ambientTournaments:0,ambientRankChecks:0,ambientEdgeDeletionChecks:0,coreRedundancyChecks:0,explicitWitnessChecks:0,privateSlotChecks:0,randomAmbientGraphs:0,rankPreservingRandomGraphs:0,independentExteriorSets:0,tightPairChecks:0,nonterminalUncrossingChecks:0,positiveIntersectionChecks:0,terminalExceptions:0};
  const assert=(x,m)=>{if(!x)throw Error(m)};
  function pop(x){x>>>=0;let c=0;while(x){x=(x&(x-1))>>>0;c++}return c}
  function graph(n){return Array.from({length:n},()=>0)}
  function edge(A,i,j){assert(i!==j,"loop");A[i]|=1<<j;A[j]|=1<<i}
  function edges(A){const E=[];for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(A[i]&(1<<j))E.push([i,j]);return E}
  function independent(A,m){for(let i=0;i<A.length;i++)if((m&(1<<i))&&(A[i]&m))return false;return true}
  function triangleFree(A){return edges(A).every(([i,j])=>!(A[i]&A[j]))}
  const mask=(vs)=>vs.reduce((m,v)=>m|(1<<v),0);
  const full=n=>(1<<n)-1;
  function table(A){let R=new Uint8Array(1<<A.length);for(let m=1;m<R.length;m++){let b=m&-m,i=31-Math.clz32(b),rest=m^b;R[m]=Math.max(R[rest],1+R[rest&~A[i]])}return R}
  function exactRank(A,m=full(A.length)){const memo=new Map([[0,0]]);function go(k){if(memo.has(k))return memo.get(k);let v=-1,d=-1;for(let b=k;b;b&=b-1){const i=31-Math.clz32(b&-b),z=pop(A[i]&k);if(z>d){v=i;d=z}}if(d===0)return pop(k);const rest=k&~(1<<v),r=Math.max(go(rest),1+go(rest&~A[v]));memo.set(k,r);return r}return go(m)}
  function without(A,i,j){const B=A.slice();B[i]&=~(1<<j);B[j]&=~(1<<i);return B}
  const pairList=r=>{let a=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)a.push([i,j]);return a};
  function arcs(r,code,radix){const M=Array.from({length:r},()=>Array(r).fill(false));for(const [i,j] of pairList(r)){let c=code%radix;code=Math.floor(code/radix);if(c!==1)M[i][j]=true;if(c!==0)M[j][i]=true}return M}
  function fan(r,M){let A=graph(3*r+2);edge(A,0,1);for(let i=0;i<r;i++){const t=2+3*i,x=t+1,y=t+2;edge(A,0,x);edge(A,1,y);edge(A,t,x);edge(A,t,y);for(let j=0;j<r;j++)if(M[i][j])edge(A,x,2+3*j+2)}return A}
  function required(r,U,g){
    const rem=[],K=[],D=[];for(let i=0;i<r;i++){let m=(U>> (2+3*i))&7;rem[i]=m;if(m===0)K.push(i);else if(m!==7)D.push(i)}
    const u=U&1,v=(U>>1)&1,R=[];
    if(!u&&!v){assert(D.length===0,"endpoint-free shape");return R}
    if(u!==v){assert(D.length===1,"one-endpoint shape");const i=D[0];assert(rem[i]===(u?3:5),"partial orientation shape");for(const k of K)R.push(u?[k,i]:[i,k]);return R}
    if(D.length===1){assert(g===r&&(rem[D[0]]===2||rem[D[0]]===4),"retained edge shape");return R}
    assert(D.length===2,"two endpoint split shape");const i=D.find(j=>rem[j]===5),j=D.find(j=>rem[j]===3);assert(i!==undefined&&j!==undefined,"split survivors");
    R.push([i,j]);for(const k of K){R.push([i,k],[k,j])}return R;
  }
  for(let r=1;r<=3;r++){
    const k=pairList(r).length,ts=Array.from({length:2**k},(_,i)=>{const M=arcs(r,i,2);return {M,R:table(fan(r,M))}});
    for(let a=0;a<3**k;a++){
      const M=arcs(r,a,3),A=fan(r,M),R=table(A),F=full(A.length);out.orientationFans++;
      const refs=ts.filter(t=>pairList(r).every(([i,j])=>(!t.M[i][j]||M[i][j])&&(!t.M[j][i]||M[j][i])));
      for(let U=1;U<=F;U++){let size=pop(U);if(size%3)continue;let g=size/3;if(g>r||R[F^U]>r+1-g)continue;
        out.optimalPunctures++;const forced=required(r,U,g);
        for(const t of refs){let good=forced.every(([i,j])=>t.M[i][j]),actual=t.R[F^U]<=r+1-g;assert(good===actual,"forced orientation characterization");out.refinementComparisons++;out.forcedOrientationComparisons+=forced.length}
      }
    }
  }
  function ambient(r,D){
    const F=3*r+2,A=graph(6*r+2),M=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>i!==j)),B=fan(r,M);
    for(const [i,j] of edges(B))edge(A,i,j);
    const t=i=>2+3*i,x=i=>t(i)+1,y=i=>t(i)+2,s=i=>F+3*i,p=i=>s(i)+1,q=i=>s(i)+2;
    for(let i=0;i<r;i++){edge(A,s(i),p(i));edge(A,s(i),q(i));edge(A,p(i),0);edge(A,p(i),t(i));edge(A,q(i),x(i));for(let j=0;j<r;j++)if(D[i][j])edge(A,p(i),q(j))}
    return {A,F,t,x,y,s,p,q};
  }
  function auditAmbient(r,D){
    const {A,F,t,x,y,s,p,q}=ambient(r,D);const I=Array.from({length:r},(_,i)=>i);
    const all=(fn,...omit)=>I.filter(i=>!omit.includes(i)).map(fn);
    assert(triangleFree(A),"ambient triangle");assert(exactRank(A)===2*r+1,"ambient rank");out.ambientRankChecks++;out.ambientTournaments++;
    const cert=(i,j,vs)=>{const m=mask(vs);assert(pop(m)===2*r+2,"certificate cardinality");assert(A[i]&(1<<j),"missing edge");assert(independent(without(A,i,j),m),"bad edge witness");assert(!independent(A,m),"witness already independent");out.explicitWitnessChecks++};
    cert(0,1,[0,1,...all(t),...all(s)]);
    const core=full(F);
    for(let i=0;i<r;i++){
      cert(0,x(i),[0,x(i),y(i),...all(t,i),...all(s)]);
      cert(1,y(i),[1,x(i),y(i),...all(t,i),...all(s)]);
      cert(t(i),x(i),[1,t(i),x(i),...all(t,i),...all(s)]);
      cert(t(i),y(i),[0,t(i),y(i),...all(t,i),...all(s)]);
      cert(p(i),0,[p(i),q(i),...all(s,i),0,...all(y)]);
      cert(p(i),t(i),[p(i),q(i),...all(s,i),1,...all(t)]);
      cert(q(i),x(i),[p(i),q(i),...all(s,i),1,...all(x)]);
      cert(s(i),p(i),[...all(s),p(i),1,...all(x)]);
      cert(s(i),q(i),[...all(s),q(i),0,...all(t)]);
      for(let j=0;j<r;j++)if(i!==j){
        cert(x(i),y(j),[p(j),q(j),...all(s,j),x(i),y(i),y(j),...all(t,i,j)]);
        assert(exactRank(without(A,x(i),y(j)),core)===r+1,"core redundancy");out.coreRedundancyChecks++;
        if(D[i][j])cert(p(i),q(j),[p(i),q(i),p(j),q(j),...all(s,i,j),y(i),y(j),...all(t,i,j)]);
      }
    }
    for(const [i,j] of edges(A)){assert(exactRank(without(A,i,j))===2*r+2,"edge not critical");out.ambientEdgeDeletionChecks++}
    const T=mask([...all(t),...all(s)]),S=mask(all(s));
    assert(independent(A,T)&&pop(T)===2*r&&!(A[0]&T)&&!(A[1]&T),"invalid critical edge witness");
    let outside=full(A.length)&~(T|3);
    for(let i=0;i<r;i++){let privateT=0,privateS=0;for(let b=outside;b;b&=b-1){const w=31-Math.clz32(b&-b);if((A[w]&T)===(1<<t(i)))privateT|=1<<w;if((A[w]&T)===(1<<s(i)))privateS|=1<<w}assert(privateT===mask([x(i),y(i)])&&privateS===(1<<q(i)),"incorrect private slots");out.privateSlotChecks++}
    let N=S;for(const v of all(s))N|=A[v];assert((full(A.length)&~N)===core,"incorrect residual");
    auditExterior(A,core,S,full(A.length)&~(core|S),r);
  }
  function auditExterior(A,F,S,W,r){
    const vs=[];for(let b=W;b;b&=b-1)vs.push(31-Math.clz32(b&-b));
    const data=new Map();for(let m=0;m<(1<<vs.length);m++){
      let J=0,N=0;for(let i=0;i<vs.length;i++)if(m&(1<<i)){J|=1<<vs[i];N|=A[vs[i]]}
      if(!independent(A,J))continue;
      let B=N&S,U=N&F,g=pop(J)-pop(B),f=pop(U)-3*g;
      assert(g<=r+1&&f>=-1,"gain budget");
      if(g===r+1)assert(U===F&&f===-1,"terminal gain");
      else assert(f>=0,"nonterminal gain");
      data.set(J,{B,U,g,f});out.independentExteriorSets++;
    }
    const tight=[...data].filter(([j,d])=>d.f===0);
    for(const [J,a] of tight)for(const [K,b] of tight){
      const union=data.get(J|K);if(!union)continue;const inter=data.get(J&K);
      let left=3*pop(J&K),right=3*pop(a.B&b.B)+pop(a.U&b.U);
      assert(union.f===left-right&&right<=left+1,"tight overlap identity");out.tightPairChecks++;
      if(union.U!==F){assert(union.f===0&&inter.f===0&&inter.B===(a.B&b.B)&&inter.U===(a.U&b.U),"uncrossing");out.nonterminalUncrossingChecks++;if(inter.U)out.positiveIntersectionChecks++}
      if(union.f===-1)out.terminalExceptions++;
    }
  }
  for(let r=1;r<=4;r++)for(let d=0;d<2**pairList(r).length;d++)auditAmbient(r,arcs(r,d,2));
  // Terminal example with two disjoint gain-one blocks and exactly one shared core neighbor.
  {
    const F=fan(1,[[false]]),A=graph(11);for(const [i,j] of edges(F))edge(A,i,j);
    for(const [i,j] of [[5,7],[5,8],[6,9],[6,10],[7,0],[7,2],[8,3],[9,1],[9,2],[10,4]])edge(A,i,j);
    assert(triangleFree(A)&&exactRank(A)===4,"terminal sharp example");
    auditExterior(A,31,mask([5,6]),mask([7,8,9,10]),1);
  }
  // Enlarge an ambient example by independent matching components to test
  // nontrivial overlapping tight sets and intersection of their pools.
  {
    const {A:base,F,s}=ambient(2,arcs(2,0,2));const A=graph(base.length+6);
    for(const [i,j] of edges(base))edge(A,i,j);
    let S=mask([s(0),s(1)]);for(let i=0;i<3;i++){let a=base.length+2*i;edge(A,a,a+1);S|=1<<a}
    assert(triangleFree(A)&&exactRank(A)===8,"matching extension");
    auditExterior(A,full(F),S,full(A.length)&~(full(F)|S),2);
  }
  let seed=9123671;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  for(let rep=0;rep<1500;rep++){
    const r=1+rng(3),F=3*r+2,s=1+rng(3),w=1+rng(6),n=F+s+w,M=arcs(r,rng(3**pairList(r).length),3),A=graph(n),base=fan(r,M);
    for(const [i,j] of edges(base))edge(A,i,j);
    const FS=full(F),SS=full(F+s)^FS,WS=full(n)^full(F+s);
    for(let i=F+s;i<n;i++){let pool=0;for(let j=0;j<F;j++)if(rng(5)===0&&!(A[j]&pool))pool|=1<<j;for(let j=0;j<F;j++)if(pool&(1<<j))edge(A,i,j);let b=1+rng((1<<s)-1);for(let j=0;j<s;j++)if(b&(1<<j))edge(A,i,F+j)}
    for(let i=F+s;i<n;i++)for(let j=i+1;j<n;j++)if(rng(3)===0&&!(A[i]&A[j]))edge(A,i,j);
    out.randomAmbientGraphs++;assert(triangleFree(A),"random graph triangle");if(exactRank(A)!==s+r+1)continue;out.rankPreservingRandomGraphs++;auditExterior(A,FS,SS,WS,r);
  }
  out.passed=true;return out
}
console.log(JSON.stringify(audit(), null, 2));
