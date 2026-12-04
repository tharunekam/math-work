function independent() {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const modpow=(a,n,m)=>{let r=1n;a%=m;while(n){if(n&1n)r=r*a%m;a=a*a%m;n>>=1n}return r};
  const v2=n=>{let c=0;while((n&1n)===0n){c++;n>>=1n}return c};
  const oddtau=n=>{let z=0;for(let i=1;i*i<=n;i++)if(n%i===0)z+=i*i===n?1:2;return z};
  function tauSmall(n){let z=1;for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){let c=0;while(n%p===0n){n/=p;c++}z*=c+1}return n>1n?2*z:z}
  function prime(n){
    if(n<2n||n>=2n**64n)return false;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}
    let d=n-1n,s=0;while((d&1n)===0n){d>>=1n;s++}
    for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
      a%=n;if(a===0n)continue;let x=modpow(a,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false
    }return true
  }
  let budget=0,squares=0,logs=0,gcdchecks=0,primechecks=0;
  for(let t=3;t<8;t++){
    const a=1<<t,k=2*a;
    for(let j=1;j<=3000;j++){
      const v=v2(BigInt(j)+(1n<<BigInt(a))-BigInt(k));
      const odd=j>>v2(BigInt(j));
      const z=2*(v+1)*oddtau(odd);
      assert(z<=j+2&&(j<=k||z<=j)&&(j!==k||z===k+2),"budget");budget++
    }
  }
  for(let t=3;t<100;t++)for(let h=1;h<100;h++){assert(BigInt(t+2+h)**2n<=2n**BigInt(2*t-2)*(2n**BigInt(h)+1n),"square");squares++}
  for(let b=8;b<1000;b++){assert(BigInt(b+3)**2n<=2n**BigInt(b),"log");logs++}
  const classes={}; const D=45045n,P=180180n;
  for(const p of [3n,5n,7n,11n,13n]){
    let xs=[],pow=1n;for(let a=0n;a<P;a+=4n){
      if(gcd(a+1n,P)===1n&&(p*pow+2n*a)%D===0n)xs.push(Number(a));
      pow=pow*16n%D
    }classes[String(p)]=xs;
  }
  assert(JSON.stringify(classes)===JSON.stringify({"3":[141276],"5":[],"7":[],"11":[],"13":[114556]}),"classes");
  const examples=[
    {t:3,p:"48360443567999",n:"12380273553407760",M:"184504320",f:["19","23","29","31","37","113","7537181"],q:["19","23","29","31","37"]},
    {t:4,p:"47877565366150063",n:"3137704123836010528800",M:"47233105920",f:["3","11","37","41","43","47","53","59","61","162587981"],q:["37","41","43","47","53","59"]}
  ];
  for(const ex of examples){
    let a=1<<ex.t,k=2*a,p=BigInt(ex.p),n=BigInt(ex.n),M=BigInt(ex.M),j=k+1;
    assert(prime(p),"attaining prime");primechecks++;
    assert(n===2n**BigInt(a)*p+BigInt(k)&&n%360360n===0n,"equality wheel");
    assert((n-BigInt(k)+2n**BigInt(a))%(2n**BigInt(a+4))===0n,"two congruence");
    let prod=1n;for(const f of ex.f){let q=BigInt(f);assert(prime(q),"factor prime");primechecks++;prod*=q}
    assert(new Set(ex.f).size===ex.f.length&&prod===n-BigInt(j),"factorization");
    assert(ex.q.every(s=>gcd(BigInt(s),M)===1n&&prod%BigInt(s)===0n),"outside primes");
    assert(2**ex.f.length>j+2&&2*(a+1)===k+2,"failure");
    for(let i=1;i<=3000;i++){assert(2*tauSmall(gcd(n-BigInt(i),M))<=i+2,"gcd sample");gcdchecks++}
  }
  return {budget,squares,logs,gcdchecks,primechecks,classes,examples,exit_code:0};
}
console.log(JSON.stringify(independent()));
