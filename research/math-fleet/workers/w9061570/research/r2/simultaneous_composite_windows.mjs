function compositeWindow(input) {
  const {start,step,width,perSite,primeLimit} = input;
  if(![start,step,width,perSite,primeLimit].every(Number.isSafeInteger)||start<2||step<1||width<1||perSite<1||primeLimit>1000000)throw Error('input range');
  const families=[{name:'R1',A:740,d:2391,l:136,u:199},{name:'R2',A:35730,d:83339,l:12460,u:83338}];
  const composite=new Uint8Array(primeLimit+1),primes=[];
  for(let p=2;p<=primeLimit;p++)if(!composite[p]){primes.push(p);if(p*p<=primeLimit)for(let i=p*p;i<=primeLimit;i+=p)composite[i]=1;}
  const pow=(b,e,m)=>{let x=1;for(;e;e=Math.floor(e/2),b=b*b%m)if(e%2)x=x*b%m;return x;};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let first=BigInt(start),period=BigInt(step);const used=new Set(),records=[];
  for(let round=1;round<=perSite;round++)for(let j=0;j<width;j++)for(const f of families){
    let found=false;
    for(const p of primes){
      if(p===2||p===5||f.d%p===0||f.A%p===0||used.has(p))continue;
      const h=p-1,n=Number((first+BigInt(j))%BigInt(h)),s=Number(period%BigInt(h));
      const advance=pow(10,f.u*s%h,p),a=f.A*pow(10,(f.l+(f.u*n)%h)%h,p)%p;
      const count=h/gcd(s,h);
      let cur=a;
      for(let k=0;k<Math.min(count,96);k++){
        if(cur===p-1){
          first+=period*BigInt(k);period*=BigInt(count);first%=period;
          used.add(p);records.push({round,offset:j,family:f.name,prime:p});
          found=true;break;
        }
        cur=cur*advance%p;if(cur===a)break;
      }
      if(found)break;
    }
    if(!found)throw Error('exhausted candidate primes at '+round+'/'+j+'/'+f.name);
  }
  if(first<BigInt(start)) first+=((BigInt(start)-first+period-1n)/period)*period;
  return{input,first:String(first),period:String(period),records};
}

const settings = {start:2,step:1,width:128,perSite:3,primeLimit:300000};
console.log(JSON.stringify(compositeWindow(settings),null,2));
