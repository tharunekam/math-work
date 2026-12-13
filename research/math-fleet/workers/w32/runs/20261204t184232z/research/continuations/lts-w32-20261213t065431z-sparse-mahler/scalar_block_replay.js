function scalarBlockReplay(){
  const assert=(v,msg)=>{if(!v)throw Error(msg)},mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],norm=a=>a[0]*a[0]+a[1]*a[1],conj=a=>[a[0],-a[1]];
  const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a},bump=(m,k)=>{let v=(m.get(k)||0)+1;m.set(k,v);return v};
  const realgroups=[[[2,1]],[[3,2]],[[2,1],[3,2],[6,1],[10,1]]];
  const outergroups=[[[4,1]],[[4,1],[6,1],[10,1],[14,1],[20,1],[24,1]]];
  const h1=[1,1,-1,0,0,0,-1,-1,1,1,-1],h2=[1,0,1,1,0,-1,-1,1,-1,0,-1];
  const C=[[0n,0n],[-93n,10n],[-93n,-10n]];
  const cases=[...Array.from({length:6},(_,i)=>[i+1,11,true]),...Array.from({length:4},(_,i)=>[i+1,32,true]),...Array.from({length:6},(_,i)=>[i+1,1,false])];
  const out=[],audit=[];
  function getWords(k){
    const n=3**k;
    return Array.from({length:n},(_,i)=>Array.from({length:k},(_,j)=>Math.floor(i/3**(k-j-1))%3));
  }
  function coefficients(word,eps,L,local){
    let D=word.length*L+(local?10:0),a=Array.from({length:D+1},()=>[0n,0n]);
    const full=word.concat(eps);
    for(let j=0;j<full.length;j++){
      const v=full[j];
      if(v===0)continue;
      if(local){const h=v===1?h1:h2;for(let t=0;t<h.length;t++)a[j*L+t]=[BigInt(h[t]),0n]}
      else a[j*L]=C[v];
    }
    return a;
  }
  function ev(a,g){
    let z=[0n,0n],p=[1n,0n],gb=conj(g);
    for(let j=a.length-1;j>=0;j--){z=add(mul(z,g),mul(a[j],p));p=mul(p,gb)}
    return z;
  }
  function corr(a,b){
    const h=a.map((x,j)=>sub(x,b[j])),r=[];
    for(let t=0;t<h.length;t++){
      let c=[0n,0n];for(let i=0;i+t<h.length;i++)c=add(c,mul(h[i+t],conj(h[i])));
      r.push(c.map(String));
    }
    return r;
  }
  for(const [k,L,local] of cases){
    const w=getWords(k),n=w.length,pa=w.map(x=>x.filter(v=>v!==0).length%2),D=k*L+(local?10:0),guar=w.map(x=>k+1+x.filter(v=>v===0).length);
    const coeffA=w.map((x,i)=>coefficients(x,pa[i],L,local)),coeffB=w.map((x,i)=>coefficients(x,1-pa[i],L,local));
    const groups=local?realgroups:outergroups;
    const conf=groups.map(factors=>{
      const g=factors.reduce((z,v)=>mul(z,v.map(BigInt)),[1n,0n]),P=norm(g),A=coeffA.map(a=>ev(a,g)),B=coeffB.map(a=>ev(a,g));
      assert(new Set(A.concat(B).map(x=>x.join(","))).size===2*n,"distinct endpoints");
      const zero=Array(k).fill(0),W=norm(ev(coefficients(zero,1,L,local),g)),W2=norm(ev(coefficients(zero,2,L,local),g));
      let R2=0n;for(const x of A.concat(B))if(norm(x)>R2)R2=norm(x);
      let powers=[1n];for(let j=0;j<D;j++)powers.push(powers[j]*P);
      return {factors,P,A,B,W,W2,R2,powers,labels:new Set(),gg:0n,maxA:0,maxB:0,minpin:Infinity,minW:Infinity,maxW:0,extra:0,valuationChecks:0};
    });
    // Independently evaluate the normalized Gaussian block coefficient masks
    // at the large outer angle, including for the real local P=5 cases.
    const bigG=outergroups[1].reduce((z,v)=>mul(z,v.map(BigInt)),[1n,0n]);
    const ga=local?w.map((x,i)=>ev(coefficients(x,pa[i],1,false),bigG)):null,gb=local?w.map((x,i)=>ev(coefficients(x,1-pa[i],1,false),bigG)):null;
    const map=new Map(),rev=new Map(),outerMap=new Map(),outerRev=new Map();
    let first=null,mergingEdges=0,mergingPinsA=0,mergingPinsB=0;
    for(let i=0;i<n;i++){
      const rows=conf.map(()=>new Map()),rowMerge=new Map();let rowException=false;
      for(let j=0;j<n;j++){
        let lo=0,hi=D;
        while(lo<=D&&coeffA[i][lo][0]===coeffB[j][lo][0]&&coeffA[i][lo][1]===coeffB[j][lo][1])lo++;
        while(hi>=0&&coeffA[i][hi][0]===coeffB[j][hi][0]&&coeffA[i][hi][1]===coeffB[j][hi][1])hi--;
        assert(lo<=hi,"nonzero difference");const span=hi-lo;
        const ls=[];
        for(let t=0;t<conf.length;t++){
          const c=conf[t],v=norm(sub(c.A[i],c.B[j]));assert(v>0n,"positive label");ls.push(v);c.labels.add(v);c.gg=gcd(c.gg,v);c.maxA=Math.max(c.maxA,bump(rows[t],v));
          // For outer coefficients every nonzero alphabet difference has
          // norm coprime to all selected primes; real coefficients <=2.
          const power=c.powers[D-span];assert(v%power===0n&&gcd(v/power,c.P)===1n,"exact pair-dependent prime valuation");c.valuationChecks++;
        }
        const small=ls[0],large=ls[ls.length-1];
        if(map.has(large))assert(map.get(large)===small,"exact control maps to scalar label");else map.set(large,small);
        if(!rev.has(small))rev.set(small,new Map());
        const bucket=rev.get(small);
        if(bucket.size&&!bucket.has(large)){
          if(first===null){const prior=bucket.values().next().value;first={label:String(small),prior,other:[i,j],prior_words:[w[prior[0]],w[prior[1]]],other_words:[w[i],w[j]],prior_corr:corr(coeffA[prior[0]],coeffB[prior[1]]),other_corr:corr(coeffA[i],coeffB[j])}}
        }
        // Count each edge whose large label differs from the first large label
        // observed for its small scalar label.
        if(bucket.size&&bucket.keys().next().value!==large)mergingEdges++;
        if(!bucket.has(large))bucket.set(large,[i,j]);
        if(rowMerge.has(small)&&rowMerge.get(small)!==large)rowException=true;else rowMerge.set(small,large);
        if(local){
          const gL=norm(sub(ga[i],gb[j]));
          if(outerMap.has(gL))assert(outerMap.get(gL)===small,"Gaussian decoder transports");else outerMap.set(gL,small);
          if(outerRev.has(small))assert(outerRev.get(small)===gL,"no extra merger at P=5 relative to Gaussian control");else outerRev.set(small,gL);
        }
      }
      if(rowException)mergingPinsA++;
      for(let t=0;t<conf.length;t++){
        const c=conf[t],row=rows[t];c.minpin=Math.min(c.minpin,row.size);
        if(c.W===c.W2){const m=row.get(c.W)||0;assert(m>=guar[i],"designated A");c.minW=Math.min(c.minW,m);c.maxW=Math.max(c.maxW,m);c.extra+=m-guar[i]}
      }
    }
    // Separate column traversal: counts all opposite-color pinned fibers,
    // without storing every row and column histogram simultaneously.
    for(let j=0;j<n;j++){
      const rows=conf.map(()=>new Map()),rowMerge=new Map();let rowException=false;
      for(let i=0;i<n;i++){
        let small,large;
        for(let t=0;t<conf.length;t++){
          const c=conf[t],v=norm(sub(c.A[i],c.B[j]));c.maxB=Math.max(c.maxB,bump(rows[t],v));if(t===0)small=v;if(t===conf.length-1)large=v;
        }
        if(rowMerge.has(small)&&rowMerge.get(small)!==large)rowException=true;else rowMerge.set(small,large);
      }
      if(rowException)mergingPinsB++;
      for(let t=0;t<conf.length;t++){
        const c=conf[t],row=rows[t];
        if(c.W===c.W2){const m=row.get(c.W)||0;assert(m>=guar[j],"designated B");c.minW=Math.min(c.minW,m);c.maxW=Math.max(c.maxW,m);c.extra+=m-guar[j]}
      }
    }
    const angles=conf.map(c=>({factors:c.factors,P:Number(c.P),D,K:c.labels.size,gcd:String(c.gg),subperiod:c.R2<c.P**BigInt(2*D),minPinnedDistinctA:c.minpin,maxfiberA:c.maxA,maxfiberB:c.maxB,homometric:c.W===c.W2,minDesignated:c.W===c.W2?c.minW:null,maxDesignated:c.W===c.W2?c.maxW:null,extraDesignated:c.extra}));
    out.push({k,L,local,n,edges:n*n,angles,formal_merger_labels:Array.from(rev.values()).filter(v=>v.size>1).length,max_formal_per_actual:Math.max(...Array.from(rev.values(),v=>v.size)),palette_deficit:map.size-rev.size});
    audit.push({k,L,local,n,valuationChecks:conf.reduce((a,c)=>a+c.valuationChecks,0),mergingEdges,mergingPinsA,mergingPinsB,Gaussian_control_bijective:local?outerMap.size===outerRev.size:null,Gaussian_control_palette:local?outerMap.size:null,first});
  }
  return {out,audit};
}
console.log(JSON.stringify(scalarBlockReplay(),null,2));
