function replay(input){
  function gcd(a,b){while(b!==0n){const c=a%b;a=b;b=c}return a<0n?-a:a}
  const det=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
  const nrm=z=>z[0]**2n+z[1]**2n;
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
  const out=[];
  for(const rec of input){
    const {L,n,b}=rec; const primes=rec.primes.map(BigInt);const A=[],B=[];
    for(const g of rec.groups){
      const q=BigInt(g.q), D=BigInt(g.D), [x,y]=g.V.map(BigInt),a=g.a0.map(BigInt),bb=g.b0.map(BigInt);
      if(nrm(g.V.map(BigInt))*q!==BigInt(rec.Q)**2n)throw Error("factor norm");
      for(let j=0;j<L;j++)for(let k=0;k<L;k++){
        const u=2n*q*q*D*BigInt(j),v=2n*q*D*BigInt(k);
        A.push({z:[a[0]+x*u-y*v,a[1]+y*u+x*v],h:g.h,type:g.type});
        B.push({z:[bb[0]+x*u-y*v,bb[1]+y*u+x*v],h:g.h,type:g.type});
      }
    }
    const an=A.map(a=>nrm(a.z)),bn=B.map(b=>nrm(b.z)),all=new Set(),local=[new Set(),new Set()];
    let max=0n,gcdAll=0n, triples=0,quadPins=0,maxM=0,minP=n,exactOne=0,exactTwo=0,checked=0;
    for(const v of [...an,...bn])if(v>max)max=v;
    if(new Set([...A,...B].map(a=>a.z.join(","))).size!==2*n)throw Error("disjointness");
    for(let i=0;i<n;i++){
      const map=new Map(),a=A[i];let hasQuad=false;
      for(let j=0;j<n;j++){
        const bb=B[j],d=an[i]+bn[j]-2n*dot(a.z,bb.z);
        if(d<=0n)throw Error("zero");
        all.add(d);if(gcdAll!==1n)gcdAll=gcd(gcdAll,d);
        if(!map.has(d))map.set(d,[]);map.get(d).push(j);
        if(a.h===bb.h)local[a.type].add(d);
        for(let k=0;k<primes.length;k++){
          const p=primes[k],inside=k>=bb.type*b&&k<(bb.type+1)*b,same=((a.h>>k)&1)===((bb.h>>k)&1);
          if((d%p===0n)!==(inside||same))throw Error("support");
          if(inside&&same){if(d%(p*p)===0n)throw Error("expected exact valuation one");exactOne++}
          if(!inside&&same){if(d%(p*p)!==0n)throw Error("expected at least valuation two");exactTwo++}
          checked++;
        }
      }
      minP=Math.min(minP,map.size);
      for(const js of map.values()){
        maxM=Math.max(maxM,js.length);if(js.length>=4)hasQuad=true;
        for(let k=0;k<js.length;k++)for(let l=k+1;l<js.length;l++)for(let m=l+1;m<js.length;m++){
          const [x,y,z]=[B[js[k]],B[js[l]],B[js[m]]];
          if(x.type!==y.type||x.type!==z.type)continue;
          const q=primes.slice(x.type*b,(x.type+1)*b).reduce((a,b)=>a*b,1n),d=det(x.z,y.z,z.z);
          if(!d||d%q**4n!==0n)throw Error("triangle area obstruction");
          triples++;
        }
      }
      if(hasQuad)quadPins++;
    }
    if(all.size!==rec.palette||gcdAll!==BigInt(rec.rawGcd)||max!==BigInt(rec.maxRadius2)||minP!==rec.minPinned||maxM!==rec.maxMultiplicity||local.some((x,i)=>x.size!==rec.localPalettes[i]))throw Error("replay mismatch");
    out.push({n,completePairs:n*n,actualPalette:all.size,quadPins,trianglesWithSameModulus:triples,checked,exactOne,exactTwo});
  }
  return out;
}
console.log(JSON.stringify(replay(require('./partial-moduli.json')),null,2));
