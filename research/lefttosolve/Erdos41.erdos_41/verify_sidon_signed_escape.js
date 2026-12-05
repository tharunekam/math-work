// Reproduce deterministic exact-integer finite checks of SidonSignedEscape.md.
// Safe integers: all tested vertices and signed sums are below 2^53.
console.log(JSON.stringify((function verify() {
  const M=100, N=72, trials=16;
  let seed=0x5eeda11, checks=0, pairChecks=0, prefixes=0, minLegal=Infinity, maxSidonBad=0, maxEscapeBad=0, doubleChecks=0;
  function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
  function g(n){let s=0;for(let k=1;k<=n;k*=2)s+=k**3;return n**3+s;}
  function assert(p,m){if(!p)throw new Error(m);}
  for(let trial=0;trial<trials;trial++){
    let A=[1,2,4];
    for(let n=4;n<=N;n++){
      const lo=M*g(n), hi=lo+M*n*n;
      const B=new Set(), E=new Set();
      for(let j=0;j<A.length;j++)for(let i=j;i<A.length;i++){
        const s=A[i]+A[j];
        for(const k of A){let x=s-k;if(lo<=x&&x<=hi)B.add(x);}
        for(let x=Math.max(lo,s-n);x<=Math.min(hi,s+n);x++)E.add(x);
      }
      assert(B.size<=8*n*n,"Sidon budget");
      assert(E.size<=30*n*n,"escape budget");
      const bad=new Set([...B,...E]);
      assert(hi-lo+1-bad.size>=62*n*n,"available budget");
      minLegal=Math.min(minLegal,(hi-lo+1-bad.size)/(n*n));
      maxSidonBad=Math.max(maxSidonBad,B.size);
      maxEscapeBad=Math.max(maxEscapeBad,E.size);
      let x;do{x=lo+Math.floor(random()*(hi-lo+1));}while(bad.has(x));
      A.push(x);
      prefixes++;
      const sums=new Set();
      for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++){
        const v=A[i]+A[j];
        assert(!sums.has(v),"direct B2 collision");sums.add(v);pairChecks++;
      }
      assert(A[n-1]-A[n-2]>=(n-1)**2/2,"gap");
      assert(A[n-1]<=4*M*n**3,"cubic bound");
    }
    for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=0;k<A.length;k++){
      if(k===i||k===j)continue;
      let n=1+Math.max(i,j,k);
      if(n<4)continue;
      assert(Math.abs(A[i]+A[j]-A[k])>n,"direct signed escape");checks++;if(i===j)doubleChecks++;
    }
    assert(A[0]+A[0]+A[2]===3*A[1],"planted B3 failure");
  }
  return {trials,N,prefixes,pairChecks,properSignedChecks:checks,repeatedPositiveChecks:doubleChecks,minLegalRatio:minLegal,maxSidonBad,maxEscapeBad,allPassed:true};
})(),null,2));
