// Exact original witnesses on prime-root inputs m^2+2 above the three-trillion all-input prefix.
// Node.js with no dependencies. Each residual is tested by every prime up to its integer square root.
function solve(first,last) {
  const composite = new Uint8Array(last+1), primes=[];
  composite[0]=composite[1]=1;
  for(let q=2;q<=last;q++)if(!composite[q]) {
    primes.push(q);
    if(q*q<=last)for(let d=q*q;d<=last;d+=q)composite[d]=1;
  }
  const max=last*last+2,f=[0,1];
  while(f.at(-1)<=max)f.push(f.at(-2)+f.at(-1));
  const shifts=[];
  for(let i=2;f[i]<=max;i++)if(f[i]%2===1)for(let j=2;f[j]*f[j]<=max;j++) {
    if(f[j]%2===0)continue;
    const h=f[i]+f[j]*f[j];
    if(h+3<=max)shifts.push({h,i,j});
  }
  shifts.sort((a,b)=>a.h-b.h||a.i-b.i||a.j-b.j);
  const distinct=shifts.filter(({h},i)=>i===0||shifts[i-1].h!==h);
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let encoded="",roots=0,minP=Infinity,maxP=0,lastRoot=0,firstRoot=0;
  for(const m of primes){
    if(m<first)continue;
    const n=m*m+2;
    let lo=0,hi=distinct.length;
    while(lo<hi){const mid=(lo+hi)>>1;if(distinct[mid].h+3<=n)lo=mid+1;else hi=mid;}
    let accepted=false;
    for(let a=lo-1;a>=0;a--){
      const {h,i,j}=distinct[a],p=n-h;
      let isPrime=true;
      for(let u=0;u<primes.length;u++){
        const q=primes[u];
        if(q*q>p)break;
        if(p%q===0){isPrime=false;break;}
      }
      if(!isPrime)continue;
      if(i>63||j>63||i<2||j<2||p<3||p%2!==1||p+f[i]+f[j]**2!==n)throw Error("invalid row");
      encoded+=alphabet[i]+alphabet[j];
      minP=Math.min(minP,p);maxP=Math.max(maxP,p);roots++;lastRoot=m;if(!firstRoot)firstRoot=m;
      accepted=true;break;
    }
    if(!accepted)throw Error("Missing representation at prime root "+m);
  }
  return {first,last,firstRoot,lastRoot,roots,minP,maxP,alphabet,indexPairs:encoded};
}
const result=solve(1732051,2000000);
console.log(JSON.stringify(result));
