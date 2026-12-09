function replay(P) {
  const C=76388n,k=52,J=256,N=360360n,M=12252240n;
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const primes=[]; const composite=Array(514).fill(false);
  for(let i=2;i<=513;i++){if(!composite[i]){primes.push(i);for(let j=i*i;j<=513;j+=i)composite[j]=true}}
  check(JSON.stringify(P.map(x=>x[0]))===JSON.stringify(primes),"prime list");
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const rows=[];
  for(const [p,m,a] of P){let h=BigInt(m),l=BigInt(p);while(h%l===0n)h/=l;check(h===1n&&m>4*J&&a>0&&a<m&&a%p!==0,"unit/power");check((C*BigInt(a)**2n+52n-N)%gcd(M,BigInt(m))===0n,"wheel")}
  for(let j=1;j<=J;j++){
    if(j===k)continue;
    let d=1n,t=1;
    for(const [p,m,a] of P){
      const l=BigInt(p),v=BigInt(m);
      const x=((C*BigInt(a)**2n+52n-BigInt(j))%v+v)%v;
      check(x!==0n,"valuation not exact");
      let h=x,e=0;while(h%l===0n){d*=l;h/=l;e++}t*=e+1;
    }
    let f=1;
    for(let b=1;113*b*b<=J-k;b++){if(j===k+113*b*b)f=2}
    const budget=j+2-Number(j>k),lower=2**f*t;
    check(lower<=budget,"budget "+j);check(d<=BigInt(Number.MAX_SAFE_INTEGER),"safe JSON integer");
    rows.push([j,Number(d),f,t,lower,budget]);
  }
  const extra=[[521,12],[523,222],[557,157],[569,2]];
  for(const [p,a] of extra){check(p>513&&a>0&&a<p,"extra size");for(let j=2;j*j<=p;j++)check(p%j!==0,"extra primality");check((C*BigInt(a)**2n+1n)%BigInt(p)===0n,"extra root")}
  check(JSON.stringify(rows.find(r=>r[0]===51).slice(0,4))==="[51,57,1,4]","shift51");
  return {rows,extra,prime_count:P.length,ties:rows.filter(r=>r[4]===r[0]+2).map(r=>r[0]),strict_min:Math.min(...rows.filter(r=>r[0]>k).map(r=>r[5]-r[4]))};
}

if(typeof require!=="undefined" && require.main===module){console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8')))));}
