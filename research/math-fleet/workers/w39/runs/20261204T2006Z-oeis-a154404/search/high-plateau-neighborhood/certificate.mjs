function certifyValue(nString) {
  const n=BigInt(nString),cat=[1n],cache={},byShift=new Map();
  // Generate registered Fibonacci indices starting at F_2=1, independently.
  const f=[0n,1n]; while(f.at(-1)<=n-4n)f.push(f.at(-1)+f.at(-2));
  for(let t=0;cat.at(-1)<=n-4n;t++)cat.push(cat.at(-1)*(4n*BigInt(t)+2n)/(BigInt(t)+2n));
  for(let s=2;s<f.length;s++)for(let t=1;t<cat.length;t++){
    const z=f[s]+cat[t]; if(z+3n>n)continue;
    const k=z.toString(); if(!byShift.has(k))byShift.set(k,[]);byShift.get(k).push([s,t]);
  }
  const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a};
  const pow=(a,k,m)=>{let x=1n;while(k){if(k%2n)x=x*a%m;k/=2n;a=a*a%m}return x};
  const small=[];for(let p=2;p<=3000;p++)if(small.every(q=>p%q))small.push(p);
  function rho(m){
    for(let c=1n;c<50n;c++){
      let a=2n,b=2n;
      for(let j=0;j<160000;j++){
        a=(a*a+c)%m;b=(b*b+c)%m;b=(b*b+c)%m;
        const d=gcd(a-b,m); if(d===m)break;if(d>1n)return d;
      }
    }
    throw Error("factor search exhausted at "+m);
  }
  function verdict(m){
    if(m<2n)return ["small"];if(m===2n)return["prime"];
    for(const p0 of small){const p=BigInt(p0);if(p*p>m)return["prime"];if(m%p===0n)return["divisor",p]}
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
      if(pow(p,m-1n,m)!==1n)return ["fermat",p];
    }
    let d=m-1n,s=0;while(!(d&1n)){d/=2n;s++}
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
      let v=pow(p,d,m);if(v===1n||v===m-1n)continue;let ok=false;
      for(let j=1;j<s;j++){v=v*v%m;if(v===m-1n){ok=true;break}}
      if(!ok)return["divisor",rho(m)];
    }
    return["prime"];
  }
  function factor(m){
    if(m===1n)return [];
    let [t,d]=verdict(m);if(t==="prime")return [m];
    if(t!=="divisor")d=rho(m);
    return factor(d).concat(factor(m/d));
  }
  function pratt(m){
    const k=m.toString();if(cache[k])return;
    if(m===2n){cache[k]={base:2};return}
    const fs=factor(m-1n);fs.sort((a,b)=>a<b?-1:a>b?1:0);
    const vals=[...new Set(fs)];for(const q of vals)pratt(q);
    for(let g=2n;g<m;g++){
      if(pow(g,m-1n,m)!==1n)continue;
      if(vals.every(q=>gcd(pow(g,(m-1n)/q,m)-1n,m)===1n)){
        cache[k]={base:Number(g),factorization:fs.map(Number)};return;
      }
    }
    throw Error("no Lucas certificate for "+m);
  }
  const certified=[],triples=[];
  for(const [d0,st] of [...byShift].sort((x,y)=>Number(x[0])-Number(y[0]))){
    const m=n-BigInt(d0),[t,q]=verdict(m);
    if(t==="prime"){pratt(m);for(const [s,j] of st)triples.push([m.toString(),s,j]);}
    else if(t==="divisor"){if(!(1n<q&&q<m&&m%q===0n))throw Error("invalid strict divisor");}
    else if(t==="fermat"){if(gcd(q,m)!==1n||pow(q,m-1n,m)===1n)throw Error("invalid Fermat witness");}
    else throw Error("unexpected");
    certified.push([d0,t,q?.toString()??null]);
  }
  return {n:nString,eligibleShifts:byShift.size,classification:certified,primeCertificates:cache,triples};
}
process.stdout.write(JSON.stringify(certifyValue(process.argv[2]??"3186443884748293"))+"\n");
