function audit(){
 let seed=39187421; const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 function bas(xs){let b=[];for(let x of xs){for(const y of b)x=Math.min(x,x^y);if(x){b.push(x);b.sort((a,b)=>b-a)}}return b}
 function apply(A,x){let y=0;for(let i=0;i<A.length;i++)if((x>>>i)&1)y^=A[i];return y}
 const bil=(A,x,y)=>par(apply(A,x)&y);
 function rank(A,U){return bas(U.map(x=>U.reduce((v,y,i)=>v|(bil(A,x,y)<<i),0))).length}
 function span(U){let a=[0];for(const x of U)a=a.concat(a.map(y=>y^x));return a}
 function randAlt(m){let A=Array(m).fill(0);for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(rng()&1){A[i]|=1<<j;A[j]|=1<<i}return A}
 function mul(a,b,n,poly){let x=0;while(b){if(b&1)x^=a;b>>>=1;a<<=1;if(a&(1<<n))a^=poly}return x}
 let counts={instances:0,blockCases:0,steps:0,rankPairs:0,spectrumFibers:0,uniformDistanceChecks:0,strictBlockGains:0,conditionalLaplaceChecks:0,weightedTailChecks:0,nontrivialResidualChecks:0,sharpEnvelopeFibers:0,positiveLeakage:0,nonzeroEffectiveAfterLeakage:0,orthogonalRankChecks:0,vertexDimensionsSaved:0,sharpCrossExamples:0};
 const check=(x,label)=>{if(!x)throw Error(label)};
 function run(M,T,groups,blockCase){
  const m=T.length,h=M.length,N=1<<h,scale=1n<<BigInt(m);counts.instances++;if(blockCase)counts.blockCases++;
  const forms=Array.from({length:N},(_,a)=>M.reduce((A,B,i)=>a&(1<<i)?A.map((x,j)=>x^B[j]):A,T.slice()));
  const scalar=Array.from({length:N},(_,a)=>forms[a].map((x,j)=>x^T[j]));
  let U=Array.from({length:m},(_,i)=>1<<i),rs=forms.map(A=>rank(A,U)),initial=rs.slice(),L=[0],product=1n,den=1n,weights=[{q:0,n:1}];
  for(const group of groups){
    const H=span(group),n=H.length,old=U;
    const radical=bas(span(old).filter(x=>group.every(b=>old.every(y=>bil(scalar[b],x,y)===0))));
    U=radical.slice();const target=radical.length+rng()%(old.length-radical.length+1);const candidates=span(old);
    for(let k=candidates.length-1;k>0;k--){const i=rng()%(k+1);[candidates[i],candidates[k]]=[candidates[k],candidates[i]]}
    for(const x of candidates){if(U.length>=target)break;if(bas([...U,x]).length>U.length&&group.every(b=>U.every(y=>bil(scalar[b],x,y)===0)))U.push(x)}
    counts.vertexDimensionsSaved+=U.length-radical.length;
    const qs=H.map(b=>{const A=scalar[b],r=rank(A,old);check(rank(A,U)===0,"common isotropic");
      const t=bas(U.map(x=>old.reduce((v,y,i)=>v|(bil(A,x,y)<<i),0))).length;
      const N=bas(span(old).filter(x=>U.every(y=>bil(A,x,y)===0)));
      check(N.length===old.length-t,"orthogonal codimension");const eff=r-2*t;check(eff>=0&&rank(A,N)===eff,"orthogonal rank identity");
      counts.orthogonalRankChecks++;if(t>0){counts.positiveLeakage++;if(eff>0)counts.nonzeroEffectiveAfterLeakage++}return eff}),q=Math.min(...qs.slice(1)),maxq=Math.max(...qs),newrs=forms.map(A=>rank(A,U));counts.steps++;
    const an=qs.map(q=>1n<<BigInt(2*m-q));
    let F=0n;
    for(const r of qs){check(r%2===0,"alternating rank");const t=1n<<BigInt(m-r/2);let f=0n;for(const a of an){const x=a/t;f+=x<t?x:t}if(f>F)F=f}
    if(q===maxq){const at=1n<<BigInt(m-q/2);const one=scale+BigInt(n-1)*(1n<<BigInt(m-q));check(F===(BigInt(n)*at>one?BigInt(n)*at:one),"uniform-distance formula");counts.uniformDistanceChecks++}
    if(2n*F<BigInt(n)*(scale+(1n<<BigInt(m-maxq))))counts.strictBlockGains++;
    for(let a=0;a<N;a++)for(let i=0;i<n;i++){check(newrs[a]===newrs[a^H[i]],"new rank coset");check(rs[a]+rs[a^H[i]]>=2*newrs[a]+qs[i],"rank-pair");counts.rankPairs++}
    let seen=new Set();
    for(let a=0;a<N;a++)if(!seen.has(a)){let sum=0n,cheap=0;for(const b of H){seen.add(a^b);const d=rs[a^b]-newrs[a];check(d>=0,"rank monotonic");sum+=1n<<BigInt(m-d);if(2*d<q)cheap++}check(cheap<=1,"cheap child unique");check(sum<=F,"spectrum envelope");counts.spectrumFibers++;if(sum===F)counts.sharpEnvelopeFibers++}
    const newL=L.flatMap(a=>H.map(b=>a^b));check(new Set(newL).size===L.length*n,"direct sum");L=newL;product*=F;den*=scale;
    weights=weights.flatMap(w=>[{q:w.q,n:w.n},{q:w.q+q,n:w.n*(n-1)}]);
    seen=new Set();
    for(let a=0;a<N;a++)if(!seen.has(a)){
      let sum=0n;const rr=[];for(const b of L){seen.add(a^b);check(newrs[a^b]===newrs[a],"terminal rank constant");rr.push(initial[a^b]);sum+=1n<<BigInt(m-initial[a^b])}
      check(sum*den<=(1n<<BigInt(m-newrs[a]))*product,"coset Laplace product");counts.conditionalLaplaceChecks++;if(newrs[a]>0)counts.nontrivialResidualChecks++;
      for(let t=0;t<=m;t++){const actual=rr.filter(r=>r<=t).length,bound=weights.filter(w=>w.q<=2*(t-newrs[a])).reduce((s,w)=>s+w.n,0);check(actual<=bound,"weighted tail");counts.weightedTailChecks++}
    }
    rs=newrs;
  }
 }
 for(let it=0;it<380;it++){
  const m=3+rng()%7,h=1+rng()%6, M=Array.from({length:h},()=>randAlt(m)),T=randAlt(m),coords=Array.from({length:h},(_,i)=>1<<i),groups=[];
  while(coords.length){const n=1+rng()%Math.min(3,coords.length),g=[];for(let i=0;i<n;i++)g.push(coords.splice(rng()%coords.length,1)[0]);groups.push(g)}
  run(M,T,groups,false)
 }
 for(let it=0;it<120;it++){
  const b=2+it%2,poly=b===2?7:11,h=2*b,m=4*b,M=Array.from({length:h},()=>Array(m).fill(0)),groups=[];
  for(let j=0;j<2;j++){let g=[];for(let s=0;s<b;s++){const idx=j*b+s;g.push(1<<idx);for(let x=0;x<b;x++)for(let y=0;y<b;y++)if(mul(mul(1<<s,1<<x,b,poly),1<<y,b,poly)&1){const i=2*b*j+x,k=2*b*j+b+y;M[idx][i]|=1<<k;M[idx][k]|=1<<i}}groups.push(g)}
  run(M,it%3===0?Array(m).fill(0):randAlt(m),groups,true)
 }
 // Sharp examples: cross penalty cannot be omitted. A and A+D share
 // a nondegenerate W-block, and the residual Schur complement is prescribed.
 for(const t of [2,4,6])for(const q of [0,2,4]){
  const m=2*t+q,A=Array(m).fill(0),D=Array(m).fill(0),U=Array.from({length:m},(_,i)=>1<<i),W=U.slice(0,t);
  function edge(B,i,j){B[i]|=1<<j;B[j]|=1<<i}
  for(let i=0;i<t;i+=2){edge(A,i,i+1);edge(D,t+i,t+i+1)}
  for(let i=0;i<t;i++)edge(D,i,t+i);
  for(let i=2*t;i<m;i+=2)edge(D,i,i+1);
  const AD=A.map((x,i)=>x^D[i]);
  check(rank(D,U)===2*t+q&&rank(D,W)===0,"sharp cross geometry");
  check(rank(A,U)+rank(AD,U)===2*rank(A,W)+q,"sharp cross loss");
  counts.sharpCrossExamples++;
 }
 return counts;
}
console.log(JSON.stringify(audit()));
