function audit(data){
  const fail=(cond,msg)=>{if(!cond)throw Error(msg)};
  const ab=x=>x<0n?-x:x;
  function g(a,b){a=ab(a);b=ab(b);for(;b;){const r=a%b;a=b;b=r}return a}
  const frac=(a,b)=>{const d=g(a,b);return [a/d,b/d]};
  const sum=(x,y)=>frac(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const sq=x=>[x[0]**2n,x[1]**2n];
  const N=a=>a.reduce((s,x)=>s+x*x,0n);
  const conjugate=a=>[a[0],-a[1]],pair=(a,b)=>a.map((x,i)=>x+b[i]),diff=(a,b)=>a.map((x,i)=>x-b[i]),times=(a,k)=>a.map(x=>x*k);
  function reciprocal(z){let q=N(z);return [frac(z[0],q),frac(-z[1],q)]}
  function squared(x,y){return sum(sq(sum(x[0],y[0])),sq(sum(x[1],y[1])))}
  function modpow(a,e,n){let r=1n;for(const bit of e.toString(2)){r=r*r%n;if(bit==="1")r=r*a%n}return r}
  function isPrime(n){if(n<2n||n>=2n**64n)return false;const bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
    for(const p of bases){if(n===p)return true;if(n%p===0n)return false}
    let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}
    for(const a of bases){let x=modpow(a,d,n);if(x===1n||x===n-1n)continue;let j=0;while(++j<s){x=x*x%n;if(x===n-1n)break}if(j>=s)return false}
    return true;
  }
  const counters={configurations:0,completeMixedEdges:0,exactQuotientChecks:0,sameSignChecks:0,privatePrimeChecks:0,overlapBudgetChecks:0,commonSecantChecks:0,factorCertificates:0,distinctPrimes:0,comparisonFields:0};
  const primes=new Set(),rows=[];
  function verify(A0,B0,F0,T,expected,name){
    const A=A0.map(z=>z.map(BigInt)),B=B0.map(z=>z.map(BigInt)),P=A.map(N),Q=B.map(N),X=A.map(reciprocal),Y=B.map(reciprocal),F=Object.fromEntries(Object.entries(F0).map(([k,v])=>[k,v.map(BigInt)]));
    fail(A.length===B.length&&new Set(A.map(String)).size===A.length&&new Set(B.map(String)).size===B.length,"balanced distinct");
    const aSet=new Set(A.map(String));fail(B.every(b=>!aSet.has(String(times(b,-1n)))),"disjoint physical endpoints");
    for(const [q,fs] of Object.entries(F)){fail(fs.reduce((s,p)=>s*p,1n)===BigInt(q)&&new Set(fs.map(String)).size===fs.length,"factor product");for(const p of fs){if(!primes.has(String(p)))fail(p%4n===1n&&isPrime(p),"independent prime certificate");primes.add(String(p))}counters.factorCertificates++}
    let all=new Set(),cols=B.map(()=>new Set()),rowSizes=[],bad=B.map(()=>[]),supportPairs=new Set(),maxFiber=0,fullErasure=0,goodTests=0,sameSign=0,badIncidences=0;
    let factorNorms=[...new Set(Q.map(String))].map(BigInt);
    const H=Q.map(q=>factorNorms.reduce((s,t)=>{let d=q===t?1n:g(q,t);return d>s?d:s},1n));
    let D=T===null?null:BigInt(T),inDisk=z=>D!==null&&25n*N(diff(z,[D,0n]))<D*D;
    for(let i=0;i<A.length;i++){
      const row=new Map(),records=[];
      for(let j=0;j<B.length;j++){
        let L=squared(X[i],Y[j]),k=L.join("/");
        fail(L[0]>0n&&L[1]>0n&&g(L[0],L[1])===1n,"reduced positive label");
        all.add(k);cols[j].add(k);if(!row.has(k))row.set(k,[]);row.get(k).push(j);records.push(L);
        const p=P[i],q=Q[j],den=L[1];
        if(p!==q&&g(p,q)===1n){
          const erased=g(den,q)===1n;
          if(erased)fullErasure++;
          if(inDisk(A[i])&&inDisk(B[j])){
            const lock=String(A[i])===String(diff(times(conjugate(B[j]),2n),B[j]));
            fail(erased===lock,"independent full erasure identity");goodTests++;
            if(A[i][1]*B[j][1]>=0n){fail(!erased,"same-sign");sameSign++}
          }
          if(g(den,q)>1n&&g(den,p)>1n)supportPairs.add([p,q].sort((a,b)=>a<b?-1:a>b?1:0).join(","));
        }
      }
      rowSizes.push(row.size);for(const ids of row.values()){
        maxFiber=Math.max(maxFiber,ids.length);
        if(new Set(ids.map(j=>String(Q[j]))).size<2)continue;
        for(const j of ids){
          const q=Q[j],J=g(P[i],q);let E=1n;
          for(const p of F[String(q)])if(P[i]%p!==0n){const canceled=records[j][1]%p!==0n;
            fail(canceled===(N(pair(A[i],B[j]))%p===0n),"private erasure exact numerator");if(canceled)E*=p;counters.privatePrimeChecks++}
          fail(E*J*H[j]>=q,"actual competing norm overlap");counters.overlapBudgetChecks++;badIncidences++;
          if(P[i]!==q)bad[j].push({i,E,J});
        }
      }
    }
    for(let j=0;j<B.length;j++)for(let k=0;k<bad[j].length;k++)for(let t=k+1;t<bad[j].length;t++){
      let u=bad[j][k],v=bad[j][t],s=N(diff(A[u.i],A[v.i])),e=g(u.E,v.E),J=u.J>v.J?u.J:v.J;
      fail(s%e===0n&&s*J*J*H[j]*H[j]>=Q[j],"weighted actual secant");counters.commonSecantChecks++;
    }
    const row={name,n:A.length,K:all.size,edges:A.length*B.length,minPin:Math.min(...rowSizes),reverseMinPin:Math.min(...cols.map(s=>s.size)),maxFiber,badIncidences,fullErasure,exactQuotientChecks:goodTests,sameSignEdges:sameSign,retainedClassPairs:supportPairs.size};
    if(expected)for(const [k,v] of Object.entries(row))if(k!=="name"){fail(expected[k]===v,`${name} ${k} expected ${expected[k]} got ${v}`);counters.comparisonFields++}
    counters.configurations++;counters.completeMixedEdges+=row.edges;counters.exactQuotientChecks+=goodTests;counters.sameSignChecks+=sameSign;rows.push(row);
    return {row,labels:A.map((a,i)=>B.map((b,j)=>squared(X[i],Y[j]).map(String)))};
  }
  const close=z=>[z,[z[0],String(-BigInt(z[1]))]];
  const shellReview=[];
  for(let i=0;i<data.shells.length;i++){
    const s=data.shells[i],A=[...close(s.a),...s.B.flatMap(close)],C=[...close(s.a),...s.C.flatMap(close)],core=s.B.flatMap(close);
    const ar=verify(A,A,s.F,s.T,s.constructed,`shell-${i}-constructed`);
    verify(C,C,s.F,s.T,s.control,`shell-${i}-control`);
    verify(core,core,s.F,s.T,s.core,`shell-${i}-core`);
    const P=N(s.a.map(BigInt)),wanted=frac(4n,P).map(String).join("/");
    const fiber=ar.labels[0].filter(x=>x.join("/")===wanted).length;
    fail(fiber===s.constructed.shellWitness.length&&fiber>=s.B.length+1,"shell fiber includes center");
    fail(s.B.every((b,j)=>N(b.map(BigInt))===N(s.C[j].map(BigInt))),"per-target norm controls");
    const changed=s.B.filter((b,j)=>String([b[0],ab(BigInt(b[1]))])!==String([s.C[j][0],ab(BigInt(s.C[j][1]))])).length;
    shellReview.push({index:i,selectedFiber:fiber,changedControlClasses:changed,allControlCluster:s.control.allDisk,completeSaving:s.control.K-s.constructed.K});
  }
  for(const b of data.blocks)verify(b.A,b.B,b.F,b.T,b.result,`blocks-${b.m}-${b.k}-${b.mode}`);
  // The general congruence proof needs squarefree target norms but not squarefree pin norms.
  // Here two actual bad pins attain the sharp common-erasure secant bound.
  const sharpA=[["1","-9"],["3","-6"],["9","4"]],sharpB=[["3","2"],["2","-7"],["5","-4"]],sharpF={"13":["13"],"53":["53"],"41":["41"]};
  const sharp=verify(sharpA,sharpB,sharpF,null,null,"sharp-general-pins");
  fail(sharp.labels[0][0].join("/")===sharp.labels[0][1].join("/")&&sharp.labels[0][0].join("/")===sharp.labels[0][2].join("/")&&sharp.labels[1][0].join("/")===sharp.labels[1][2].join("/"),"sharp selected actual equalities");
  const secant=N(diff(sharpA[0].map(BigInt),sharpA[1].map(BigInt)));fail(secant===13n,"sharp secant norm");
  counters.distinctPrimes=primes.size;
  return {kind:"same-worker independent exact coordinate-fraction replay, research only",counters,shellReview,rows,sharp:{A:sharpA,B:sharpB,targetFactors:sharpF,labels:sharp.labels,secantNorm:String(secant),sharedErasedProduct:"13",note:"Pins have arbitrary norms; target norms odd squarefree. The secant bound is sharp outside the cluster regime."}};
}
const fs=require('fs'); const data=JSON.parse(fs.readFileSync(process.argv[2]||'cluster-experiment.json','utf8')); console.log(JSON.stringify(audit(data),null,2));
