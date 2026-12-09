function optimizeClass(row, maxPasses=6) {
  const P=5040, primes=[2,3,5,7,11,13,17,19,...row.chain.map(x=>x.p)];
  const initial=BigInt(row.residue), coordinates=primes.map(p=>Number(initial%BigInt(p)));
  const tables=primes.map(p=>{
    const a=new Uint16Array(P),b=new Uint16Array(P), buckets=Array.from({length:p},()=>[]);
    let x=0,y=1;
    for(let i=0;i<P;i++){
      a[i]=x; b[i]=x*x%p; buckets[b[i]].push(i);
      const z=(x+y)%p; x=y; y=z;
    }
    if(x!==0 || y!==1)throw Error("invalid period");
    return {p,a,b,buckets};
  });
  const failures=new Uint8Array(P*P);
  for(let s=0;s<P;s+=3)for(let t=0;t<P;t+=3)failures[s*P+t]=100;
  function update(j,r,increment){
    const {p,a,buckets}=tables[j];
    for(let s=0;s<P;s++){
      let b=r-a[s]; if(b<0)b+=p;
      const ts=buckets[b],base=s*P;
      for(let k=0;k<ts.length;k++)failures[base+ts[k]]+=increment;
    }
  }
  for(let j=0;j<primes.length;j++)update(j,coordinates[j],1);
  let count=0;for(const fail of failures)if(fail===0)count++;
  if(count!==row.surviving)throw Error("starting count mismatch");
  const improvements=[];let stationary=false,passes=0;
  for(let pass=1;pass<=maxPasses;pass++){
    let switched=false;passes=pass;
    for(let j=1;j<primes.length;j++){
      const {p,a,b}=tables[j];
      const previous=coordinates[j];
      update(j,previous,-1);
      const hist=new Uint32Array(p);
      let free=0;
      for(let s=0;s<P;s++){
        const offset=s*P, X=a[s];
        for(let t=0;t<P;t++){
          if(failures[offset+t])continue;
          let val=X+b[t];if(val>=p)val-=p;
          hist[val]++;free++;
        }
      }
      if(free-hist[previous]!==count)throw Error("rank discrepancy");
      let next=previous;
      for(let r=0;r<p;r++)if(row.chooseLarge ? hist[r]<hist[next] : hist[r]>hist[next])next=r;
      if(next!==previous){
        switched=true;
        count=free-hist[next];
        improvements.push({pass,p,previous,next,surviving:count});
      }
      coordinates[j]=next;update(j,next,1);
    }
    if(!switched){stationary=true;break;}
  }
  let M=1n,R=0n,phi=1n;
  for(let j=0;j<primes.length;j++){
    const p=BigInt(primes[j]);let m=0n;
    while((R+M*m)%p!==BigInt(coordinates[j]))m++;
    R+=M*m;M*=p;phi*=p-1n;
  }
  const numerator=M*BigInt(count),denominator=2n*BigInt(P)**2n*phi;
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  const g=gcd(numerator,denominator);
  return {...row,previousResidue:row.residue,previousCount:row.surviving,residue:String(R),
    surviving:count,coordinates,improvements,passes,stationary,numerator:String(numerator/g),
    denominator:String(denominator/g),computedMean:Number(numerator/g)/Number(denominator/g)/Math.log((1+Math.sqrt(5))/2)**2};
}
const rows=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(rows.map(r=>optimizeClass(r)),null,2));
