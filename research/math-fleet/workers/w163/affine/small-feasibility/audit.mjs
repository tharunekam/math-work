// Independent structural audit; no claim of general kernel verification.
function audit() {
  // Exact matching and GF(2) circuit checks on small binary spaces.
  let nearSets=0, nearPairs=0, triplePairs=0, fourCircuits=0, sixCircuits=0, extensionCases=0;
  const comb = function*(a,k,s=0,p=[]) {
    if(k===0){yield p;return;}
    for(let i=s;i<=a.length-k;i++)yield* comb(a,k-1,i+1,[...p,a[i]]);
  };
  const unmatched=(A,u)=>A.filter(x=>!A.includes(x^u));
  const xor=(xs)=>xs.reduce((a,b)=>a^b,0);
  function edges(A,u) {let S=new Set(A);return A.filter(x=>x<(x^u)&&S.has(x^u));}
  function isFlat(A) {
    let S=new Set(A), a=A[0], H=A.map(x=>x^a);
    return H.every(x=>H.every(y=>S.has(x^y^a)));
  }
  for(let mask=0;mask<65536;mask++) {
    const A=Array.from({length:16},(_,i)=>i).filter(i=>mask&(1<<i));
    if(A.length%4!==1 && A.length%4!==3)continue;
    let pairs=[];
    for(let u=1;u<16;u++){let b=unmatched(A,u);if(b.length===1)pairs.push([u,b[0]]);}
    if(pairs.length<2)continue;
    nearSets++;
    for(const [[u,p],[v,q]] of comb(pairs,2)){
      if(A.length%4===1){nearPairs++;if(p!==q)throw Error("outlier uniqueness");}
      else{triplePairs++;if(p===q)throw Error("triple outliers agree");}
    }
  }
  // Enumerate size-13 sets built by adding one outlier to a 12-point
  // invariant subset in F2^4, and deterministic samples in dimensions 5,6.
  let rng=163; function next(n){rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng%n;}
  function check(A,p,u,N){
    extensionCases++;
    for(let v=1;v<N;v++){
      let E=edges(A,v);
      for(let k of [4,6]){
        for(let X of comb(E,k)){
          const z=xor(X);
          if(z!==0 && z!==v)continue;
          const F=X.flatMap(x=>[x,x^v]);
          if(k===4){fourCircuits++;if(!isFlat(F))throw Error("4 circuit not flat");}
          else{sixCircuits++;}
          if(F.includes(p))throw Error("circuit through outlier");
        }
      }
    }
  }
  for(let u=1;u<16;u++){
    const reps=Array.from({length:16},(_,i)=>i).filter(x=>x<(x^u));
    for(const R of comb(reps,6)){
      const B=R.flatMap(x=>[x,x^u]);
      for(let p=0;p<16;p++)if(!B.includes(p))check([...B,p],p,u,16);
    }
  }
  for(let m of [5,6])for(let i=0;i<500;i++){
    let N=1<<m,u=1+next(N-1);
    let reps=Array.from({length:N},(_,i)=>i).filter(x=>x<(x^u));
    for(let j=reps.length-1;j>0;j--){let k=next(j+1);[reps[j],reps[k]]=[reps[k],reps[j]];}
    let B=reps.slice(0,6).flatMap(x=>[x,x^u]);
    let outside=Array.from({length:N},(_,i)=>i).filter(x=>!B.includes(x));
    let p=outside[next(outside.length)];check([...B,p],p,u,N);
  }
  return {nearSets,nearPairs,triplePairs,fourCircuits,sixCircuits,extensionCases};
}
console.log(JSON.stringify(audit(),null,2));
