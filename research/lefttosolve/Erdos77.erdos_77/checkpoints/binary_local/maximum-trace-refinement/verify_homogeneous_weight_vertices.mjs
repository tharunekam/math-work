function enumerateHomogeneousNorm(maxN) {
  const output=[];
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const checkInteger=(x)=>{if(!Number.isSafeInteger(x))throw Error("non-exact arithmetic");return x;};
  const ceilingCache=new Map();
  function powerUpper(a,d,n) {
    // Q(t) = log_2(n); a dyadic weight yields the exact rational value.
    let k=0,m=d;while(m>a&&m%2===0){m/=2;k++;}
    if(m===a)return [1n,BigInt(n)**BigInt(k)];
    const u=n===2?1:n===3?19:n===4?2:37, v=n===3?12:n===5?16:1;
    if(BigInt(n)**BigInt(v)<2n**BigInt(u))throw Error("invalid lower exponent");
    const key=[a,d,u,v].join("/");if(ceilingCache.has(key))return ceilingCache.get(key);
    const M=1000000n,rhs=M**BigInt(v)*BigInt(a)**BigInt(u),scale=BigInt(d)**BigInt(u);
    let lo=0n,hi=M;
    while(lo<hi){const mid=(lo+hi)/2n;if(mid**BigInt(v)*scale>=rhs)hi=mid;else lo=mid+1n;}
    const value=[lo,M];ceilingCache.set(key,value);return value;
  }
  let prefixQ=1;
  for(let n=2;n<=maxN;n++) {
    const pairs=[],ix=Array.from({length:n},()=>Array(n).fill(-1));
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++){ix[i][j]=ix[j][i]=pairs.length;pairs.push([i,j]);}
    const graphCount=2**pairs.length,allGraph=graphCount-1,seen=new Uint8Array(graphCount);
    const perms=[];
    function makePermutation(used,p) {
      if(p.length===n){perms.push(pairs.map(([i,j])=>1<<ix[p[i]][p[j]]));return;}
      for(let i=0;i<n;i++)if(!(used&(1<<i)))makePermutation(used|(1<<i),[...p,i]);
    }
    makePermutation(0,[]);
    const edgesOf=[],size=[];
    for(let s=0;s<1<<n;s++){let edges=0,k=0;for(let i=0;i<n;i++)if(s&(1<<i)){k++;
      for(let j=i+1;j<n;j++)if(s&(1<<j))edges|=1<<ix[i][j];}
      edgesOf[s]=edges;size[s]=k;}
    const reps=[];let dn=n;
    for(let g=0;g<graphCount;g++){if(seen[g])continue;
      const active=[];for(let p=0;p<pairs.length;p++)if(g&(1<<p))active.push(p);
      for(const perm of perms){let m=0;for(const p of active)m|=perm[p];seen[m]=1;seen[allGraph^m]=1;}
      const homogeneous=[];let homogeneousNumber=0;
      for(let mask=(1<<n)-1;mask>0;mask--){const es=edgesOf[mask];
        if((es&g)!==0 && (es&(~g))!==0)continue;
        homogeneousNumber=Math.max(homogeneousNumber,size[mask]);
        if(!homogeneous.some(h=>(h&mask)===mask))homogeneous.push(mask);
      }
      reps.push([g,homogeneous,homogeneousNumber]);dn=Math.min(dn,homogeneousNumber);
    }
    prefixQ=Math.max(prefixQ,Math.log(n)/Math.log(dn));
    if(dn!==(n<=5?2:3)||n>7)throw Error("unanticipated canonical profile");
    if(n>=6&&BigInt(n)**16n>3n**37n)throw Error("profile maximum changed");
    let systems=0,positiveVertices=0,best=0,bestWitness=null,strict=0,exactEquality=0;
    for(const [g,cliques,homogeneousNumber] of reps){
      const selected=[],M=Array.from({length:n},()=>new Float64Array(n+1));
      const row=cliques.map(s=>Array.from({length:n},(_,i)=>+(!!(s&(1<<i)))).concat(1));
      const vertices=new Set();
      function solve(){
        systems++;
        for(let i=0;i<n;i++)M[i].set(row[selected[i]]);
        let prev=1;
        for(let col=0;col<n-1;col++){
          let pivot=col;while(pivot<n&&M[pivot][col]===0)pivot++;
          if(pivot===n)return;
          if(pivot!==col)[M[pivot],M[col]]=[M[col],M[pivot]];
          const v=M[col][col];
          for(let i=col+1;i<n;i++){
            for(let j=col+1;j<=n;j++){
              const num=checkInteger(v*M[i][j]-M[i][col]*M[col][j]);
              M[i][j]=checkInteger(num/prev);
            }
            M[i][col]=0;
          }
          prev=v;
        }
        let d=M[n-1][n-1];if(d===0)return;
        const numer=new Array(n).fill(0);
        for(let i=n-1;i>=0;i--){let value=checkInteger(d*M[i][n]);
          for(let j=i+1;j<n;j++)value=checkInteger(value-M[i][j]*numer[j]);
          numer[i]=checkInteger(value/M[i][i]);}
        if(d<0){d=-d;for(let i=0;i<n;i++)numer[i]=-numer[i];}
        if(numer.some(v=>v<=0))return;
        const div=numer.reduce(gcd,d); d/=div; for(let i=0;i<n;i++)numer[i]/=div;
        for(const mask of cliques){let w=0;for(let i=0;i<n;i++)if(mask&(1<<i))w+=numer[i];if(w>d)return;}
        const key=numer.join("/")+"/"+d;if(vertices.has(key))return;
        vertices.add(key);positiveVertices++;
        const base=n<=5?n:5;
        let upperN=0n,upperD=1n;
        for(const z of numer){const [num,den]=powerUpper(z,d,base);upperN=upperN*den+upperD*num;upperD*=den;}
        if(upperN>upperD)throw Error("positive vertex not certified: "+key);
        if(upperN===upperD)exactEquality++;else strict++;
        const x=numer.map(z=>z/d),value=x.reduce((a,z)=>a+z**prefixQ,0);
        if(value>best+1e-10){best=value;bestWitness={graph:g,edgeOrder:pairs,weightNumerators:numer,weightDenominator:d,homogeneousNumber,maximalCliqueMasks:cliques};}
      }
      function choose(start){if(selected.length===n){solve();return;}
        for(let h=start;h<=row.length-n+selected.length;h++){selected.push(h);choose(h+1);selected.pop();}}
      choose(0);
    }
    output.push({order:n,representativesUpToPermutationAndComplement:reps.length,homogeneousMinimum:dn,
      prefixDegree:prefixQ,linearSystemsExamined:systems,distinctPositiveVertices:positiveVertices,
      strictUpperCertificates:strict,unitUpperCertificates:exactEquality,
      approximateLargestFullSupportValue:best,witness:bestWitness});
  }
  return output;
}

process.stdout.write(JSON.stringify(enumerateHomogeneousNorm(7), null, 2) + "\n");
