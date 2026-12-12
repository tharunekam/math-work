function experiment(){
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a},lcm=(a,b)=>a/gcd(a,b)*b;
  const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],conj=a=>[a[0],-a[1]],scale=(a,s)=>a.map(x=>x*s),norm=a=>a[0]*a[0]+a[1]*a[1],key=a=>a.join(",");
  const product=a=>a.reduce((x,y)=>x*y,1n);
  function pow(a,e,m){let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
  function prime(p){if(p<2n||p>=2n**64n)return false;for(const q of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(p===q)return true;if(p%q===0n)return false}
    let d=p-1n,s=0;while(d%2n===0n){d/=2n;s++}
    for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%p===0n)continue;let x=pow(a%p,d,p);if(x===1n||x===p-1n)continue;let good=false;for(let i=1;i<s;i++){x=x*x%p;if(x===p-1n){good=true;break}}if(!good)return false}return true
  }
  function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
  function rep(p){let g=2n;while(pow(g,(p-1n)/2n,p)!==p-1n)g++;let r=pow(g,(p-1n)/4n,p),u=p,v=r;
    while(v*v>p){[u,v]=[v,u%v]}let w=sqrt(p-v*v);assert(v*v+w*w===p,"Cornacchia");
    return v%2n===1n?[v,w]:[w,v];
  }
  function words(f){let w=[[1n,0n]];for(const p of f)w=w.flatMap(a=>[mul(a,p),mul(a,conj(p))]);return w}
  const positive=z=>[abs(z[0]),abs(z[1])], closed=z=>[z,conj(z)];
  function cert(z,f){assert(z[0]>0n&&z[1]!==0n&&z[0]%2n===1n&&z[1]%2n===0n&&gcd(z[0],z[1])===1n,"coordinate parity/primitive");assert(new Set(f.map(String)).size===f.length&&f.every(p=>p%4n===1n&&prime(p))&&product(f)===norm(z),"prime factors");}
  function inDisk(z,T){return 25n*norm(sub(z,[T,0n]))<T*T}
  function alternate(z,f,T){const zz=positive(z);let choices=[...new Map(words(f.map(rep)).map(positive).filter(v=>v[0]>0n&&v[1]>0n&&key(v)!==key(zz)).map(v=>[key(v),v])).values()];choices.sort((a,b)=>{const d=norm(sub(a,[T,0n]))-norm(sub(b,[T,0n]));return d<0n?-1:d>0n?1:0});return choices[0]||zz}
  function full(A,B,F,T,commonMask,core){
    assert(A.length===B.length,"balanced");assert(new Set(A.map(key)).size===A.length&&new Set(B.map(key)).size===B.length,"distinct");assert(A.every(a=>a[0]>0n)&&B.every(b=>b[0]>0n),"physical disjointness");
    const n=A.length, P=A.map(norm),Q=B.map(norm), M=[...P,...Q].reduce(lcm,1n), MM=M*M;
    const AX=A.map((a,i)=>scale(conj(a),M/P[i])),BX=B.map((b,j)=>scale(conj(b),M/Q[j]));
    const actual=new Set(), cartesian=new Set(), pinSizes=[],reverseSizes=Array.from({length:n},()=>new Set()), badRecords=Array.from({length:n},()=>[]), minQ=[...P,...Q].reduce((a,b)=>a<b?a:b), normClasses=[...new Set(Q.map(String))].map(BigInt), coprimeClasses=normClasses.every((x,i)=>normClasses.slice(i+1).every(y=>gcd(x,y)===1n));
    const H=Q.map(q=>normClasses.reduce((h,v)=>{let g=v===q?1n:gcd(q,v);return g>h?g:h},1n));
    let specGcd=0n, fullErasure=0,sameSignEdges=0,exactQuotientChecks=0,privateChecks=0,secantChecks=0,budgetChecks=0,maxFiber=0, badIncidences=0;
    let supportGood=new Set(), shellWitness=[];
    for(let i=0;i<n;i++){
      const row=new Map(), numerators=[],denominators=[];
      for(let j=0;j<n;j++){
        const raw=norm(add(A[i],B[j])), den=P[i]*Q[j], d=gcd(raw,den), r=raw/d,s=den/d,k=r+"/"+s;
        const D=norm(add(AX[i],BX[j]));
        assert(raw*MM===D*den,"scaled Cartesian cross-check");
        actual.add(k);cartesian.add(String(D));specGcd=gcd(specGcd,D);reverseSizes[j].add(k);
        if(!row.has(k))row.set(k,[]);row.get(k).push(j);numerators.push(r);denominators.push(s);
        if(P[i]!==Q[j]&&gcd(P[i],Q[j])===1n){
          const eq=key(A[i])===key(sub(scale(conj(B[j]),2n),B[j]));
          const erase=gcd(s,Q[j])===1n;
          if(erase)fullErasure++;
          if(inDisk(A[i],T)&&inDisk(B[j],T)){assert(erase===eq,"cluster full-erasure iff");exactQuotientChecks++;if(A[i][1]*B[j][1]>=0n){assert(!erase,"same-sign erasure");sameSignEdges++}}
          if(gcd(s,Q[j])>1n&&gcd(s,P[i])>1n)supportGood.add([P[i],Q[j]].sort((a,b)=>a<b?-1:a>b?1:0).join(","));
        }
      }
      pinSizes.push(row.size);
      for(const [k,ids] of row){
        maxFiber=Math.max(maxFiber,ids.length);
        const classes=new Set(ids.map(j=>String(Q[j])));
        if(classes.size<2)continue;
        for(const j of ids){let E=1n;
          for(const p of F[String(Q[j])])if(P[i]%p!==0n){const er=denominators[j]%p!==0n;if(er)E*=p;privateChecks++}
          const J=gcd(P[i],Q[j]);assert(E*J*H[j]>=Q[j],"actual overlap product");budgetChecks++;badIncidences++;
          if(P[i]!==Q[j])badRecords[j].push({i,E,J});
        }
      }
      if(core!==null&&i===0){const k="4/"+P[0];shellWitness=row.get(k)||[]}
    }
    for(let j=0;j<n;j++)for(let k=0;k<badRecords[j].length;k++)for(let t=0;t<k;t++){
      const x=badRecords[j][k],y=badRecords[j][t],g=gcd(x.E,y.E),d=norm(sub(A[x.i],A[y.i]));
      assert(d%g===0n,"private erased secant divisibility");assert(d*(x.J>y.J?x.J:y.J)**2n*H[j]**2n>=Q[j],"weighted secant bound");secantChecks++
    }
    assert(actual.size===cartesian.size,"complete palette replay");
    const allDisk=A.every(a=>inDisk(a,T))&&B.every(b=>inDisk(b,T));
    if(allDisk&&coprimeClasses&&commonMask){assert(actual.size*2>=n,"linear obstruction");const m=normClasses.length;assert(supportGood.size===m*(m-1)/2,"all class pairs actually witnessed")}
    if(allDisk&&coprimeClasses){for(let j=0;j<n;j++){const eligible=badRecords[j].filter(x=>x.J===1n);assert(eligible.length<=1,"one eligible bad pin")}}
    const activePrimes=[...new Set(Object.values(F).flat().map(String))].map(BigInt).filter(p=>M%p===0n);
    assert(activePrimes.every(p=>specGcd%p!==0n),"active prime check");assert(specGcd===4n,"primitive spectrum gcd");
    return {n,K:actual.size,cartesianK:cartesian.size,edges:n*n,minPin:Math.min(...pinSizes),reverseMinPin:Math.min(...reverseSizes.map(s=>s.size)),maxFiber,badIncidences,fullErasure,sameSignEdges,exactQuotientChecks,privateChecks,budgetChecks,secantChecks,retainedClassPairs:supportGood.size,normClasses:normClasses.length,coprimeClasses,allDisk,shellWitness:shellWitness.map(j=>B[j]),spectrumGcd:specGcd,activePrimeCount:activePrimes.length,period:M,radiusSquaredOverPeriodSquared:[1n,4n*minQ]};
  }
  const shellSeeds=[
   {a:["313112033","800502"],pf:["877","2437","3061","3517","4261"],b:[
     ["313112033","-266834","5 37 601 881766572917"],
     ["313081889","-3320434","3061 3517 9106029221"],
     ["307781153","-46609778","13 877 4261 1994697113"],
     ["307073633","50114102","1997 2437 19891478437"]]},
   {a:["1563434593","31857858"],pf:["661","2437","5077","14197","21061"],b:[
     ["1563434593","-10619286","5 29 7013 25589 93940813"],
     ["1562881729","-29421446","14197 21061 8172041021"],
     ["1545089089","-185230606","37 4877 5077 2643277009"],
     ["1541388769","224911914","661 929 2437 1621441469"]]},
   {a:["910106897411","5902687020"],pf:["2437","4261","8317","14197","21061","32077"],b:[
     ["910106897411","-1967562340","17 195341 249427603077405293"],
     ["910079131907","8980208364","5 109 14197 6997 21061 726468269"],
     ["908584559363","-41165814180","8317 32077 1156229 2681742029"],
     ["899134231763","-112967857500","521 4261 369914924297181149"]]},
   {a:["5443265120219","25830341574"],pf:["2437","3061","3517","4261","5077","6277","8317"],b:[
     ["5331897775259","-883669642266","17 41 53 73 457 1901 2437 5116185601"],
     ["5354195510267","-790641082986","5 29 3061 285281593 231340513441"],
     ["5437379016827","-198709410258","8317 4261 835373337440203789"],
     ["5404241390747","539642779622","37 3001 6277 5776913 7325929789"],
     ["5394692125979","600610773414","109 353 5077 15877 9499627748489"],
     ["5372442031067","722257384902","3517 23633 89213 3962809642501"]]},
   {a:["45444516693529","24686844576"],pf:["661","877","2437","3061","3517","4261","5077","6277"],b:[
     ["44684348446489","-6735883537664","41 877 4261 39953 333599032985657"],
     ["44545454713897","-7317652655752","53 2437 396818033 39760191928601"],
     ["44820977031337","-6106786500312","17 37 113 241 541 3517 4733 13264733609"],
     ["45012104062249","-5092195958904","5077 291833 89449 15483335720813"],
     ["45099489655849","4567542840696","8641 6277 124577 304103303507453"],
     ["44735442995497","6524529076536","5 29 3061 6329 20809 34964473387229"]]}
  ];
  const shells=[];
  for(const seed of shellSeeds){const a=seed.a.map(BigInt),T=a[0],F={};F[String(norm(a))]=seed.pf.map(BigInt);cert(a,F[String(norm(a))]);const B=[],C=[];
    for(const [x,y,fs] of seed.b){const b=[BigInt(x),BigInt(y)],q=norm(b),f=fs.split(" ").map(BigInt);cert(b,f);assert(inDisk(b,T),"shell disk");assert(norm(sub(scale(b,3n),a))===4n*norm(a),"shell identity");assert(B.every(c=>gcd(q,norm(c))===1n),"disjoint target classes");F[String(q)]=f;B.push(b);C.push(alternate(b,f,T));}
    const S=[...closed(a),...B.flatMap(closed)],control=[...closed(a),...C.flatMap(closed)],core=B.flatMap(closed);
    const r=full(S,S,F,T,true,true),c=full(control,control,F,T,true,true),subr=full(core,core,F,T,true,null);
    assert(r.shellWitness.length>=B.length,"actual shell fiber");assert(S.every((v,i)=>norm(v)===norm(control[i])),"radius matched");
    shells.push({T,a,B,C,F,constructed:r,control:c,core:subr});
  }
  const bases=[10001n,1000001n,100000001n,1000000001n];
  const primeBlocks=bases.map(start=>{let found=[];for(let x=start;found.length<16;x+=2n)if(prime(x*x+36n))found.push([x,6n]);return found});
  const blocks=[];
  for(const [m,k,mode] of [[4,2,"full"],[8,3,"full"],[16,4,"full"],[16,4,"sparse"],[16,4,"unequal"]]){
    const T=product(bases.slice(0,k)),F={},A=[],B=[];
    for(let i=0;i<m;i++){let factors=primeBlocks.slice(0,k).map(b=>b[i]),w=words(factors),q=norm(w[0]),f=factors.map(norm);for(const z of w)cert(z,f);F[String(q)]=f;
      if(mode==="full"){A.push(...w);B.push(...w)}else{
        const pairCount=1+i%Math.min(4,2**(k-1)),half=w.length/2;let indices=Array.from({length:pairCount},(_,j)=>(i+3*j)%half);
        for(const h of indices){A.push(w[h],w[w.length-1-h]);const t=mode==="unequal"?(h+1)%half:h;B.push(w[t],w[w.length-1-t])}
      }
    }
    const r=full(A,B,F,T,mode!=="unequal",null);
    blocks.push({m,k,mode,T,A,B,F,result:r});
  }
  return {kind:"research-only exact finite experiments",shells,blocks,primeBlocks};
}
console.log(JSON.stringify(experiment(),(k,v)=>typeof v==='bigint'?String(v):v,2));
