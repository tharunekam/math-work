import { pathToFileURL } from "node:url";

export function primeGate(limit,N=210768){
 if(!Number.isSafeInteger(limit)||limit<2||limit>10000000||!Number.isSafeInteger(N))throw Error('range');
 const isPrime=new Uint8Array(limit+1).fill(1),allowed=new Uint8Array(limit+1).fill(1);
 isPrime[0]=isPrime[1]=0;
 for(let i=2;i*i<=limit;i++)if(isPrime[i])for(let j=i*i;j<=limit;j+=i)isPrime[j]=0;
 const bad=[];
 for(let p=2;p<=limit;p++)if(isPrime[p]){
  const n=((N%p)+p)%p;
  function mul([a,b,c],[d,e,f]){
   const s3=(b*f+c*e)%p,s4=c*f%p;
   return [(a*d+s3*n)%p,(a*e+b*d+s3+s4*n)%p,(a*f+b*e+c*d+s4)%p];
  }
  let R=[1,0,0],base=[0,1,0],power=p;
  for(;power;power=Math.floor(power/2)){if(power%2)R=mul(R,base);if(power>=2)base=mul(base,base);}
  const [c,b0,a]=R,b=(b0+p-1)%p,an=a*n%p,bn=b*n%p,d=(c+a)%p,e=(an+b)%p;
  const k0=(d*d-e*b)%p,k1=(b*d-e*a)%p,k2=(b*b-d*a)%p;
  const det=(c*k0-an*k1+bn*k2)%p;
  if(det!==0){bad.push(p);for(let m=p;m<=limit;m+=p)allowed[m]=0;}
 }
 return {bad,allowed,isPrime};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const m=Number(process.argv[2]||1980986);
  const data=primeGate(m);
  let permitted=0,total=0;
  for(let s=2;s<=m;s+=2){total++;permitted+=data.allowed[s];}
  console.log(JSON.stringify({limit:m,badPrimes:data.bad.length,oddRatios:total,permitted,excluded:total-permitted},null,2));
}
