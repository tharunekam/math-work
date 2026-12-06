function audit(){
 const abs=x=>x<0n?-x:x, norm=([x,y])=>x*x+y*y, sub=([x,y],[u,v])=>[x-u,y-v], det=([x,y],[u,v])=>x*v-y*u;
 const choose3=m=>m*(m-1)*(m-2)/6;
 const primes=[];for(let p=5;p<=30000;p+=4){let ok=true;for(let t=2;t*t<=p;t++)if(p%t===0){ok=false;break}if(ok)primes.push(p)}
 const shells=Array.from({length:30001},()=>[]);for(let x=-173;x<=173;x++)for(let y=-173;y<=173;y++){let n=x*x+y*y;if(n>0&&n<=30000)shells[n].push([BigInt(x),BigInt(y)])}
 let windows=0,triples=0,primeTests=0,sharp=0,strictImprovement=0;const byM={},byPower={};let sample=null;
 for(let N=1;N<=30000;N++){
  const pts=shells[N];if(pts.length<5)continue;let rem=N,d=1n;const fac=[];
  for(const p of primes){if(p>rem)break;if(rem%p===0){let e=0;while(rem%p===0){rem/=p;e++}fac.push([p,e]);d*=BigInt(p)**BigInt(e)}}
  if(fac.length<2)continue;
  pts.sort((a,b)=>Math.atan2(Number(a[1]),Number(a[0]))-Math.atan2(Number(b[1]),Number(b[0])));
  for(const m of [5,6,7,8]){if(pts.length<m)continue;
   const C=choose3(m),Q=choose3(Math.floor(m/2))+choose3(Math.ceil(m/2));
   for(let off=0;off<pts.length;off++){
    const w=Array.from({length:m},(_,j)=>pts[(off+j)%pts.length]);let D=1n,H=0n,chord=1n;
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){let s=norm(sub(w[i],w[j]));if(s>H)H=s;chord*=s}
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){let u=sub(w[j],w[i]),v=sub(w[k],w[i]),a=abs(det(u,v));if(a===0n||a%2n!==0n||4n*BigInt(N)*a*a!==norm(u)*norm(v)*norm(sub(u,v)))throw Error("triangle");D*=a;triples++}
    let lower=(2n**BigInt(C))*d**BigInt(Q);if(D%lower!==0n)throw Error("budget");
    for(const [p,e] of fac){if(D%BigInt(p)**BigInt(e*Q)!==0n)throw Error("power");primeTests++}
    if(D===lower)sharp++;
    let rhs=(16n*BigInt(N))**BigInt(C)*d**BigInt(2*Q);
    if(chord**BigInt(m-2)<rhs||H**BigInt(3*C)<rhs)throw Error("chord");
    let sf=fac.reduce((a,[p])=>a*BigInt(p),1n);if(d>sf){strictImprovement++;byPower[m]=(byPower[m]||0)+1}
    if(!sample&&d>sf)sample={N,m,d:String(d),sf:String(sf),H:String(H),points:w.map(p=>p.map(String))};
    byM[m]=(byM[m]||0)+1;windows++;
   }
  }
 }
 let binaryMasks=0;const minima={};
 for(let m=3;m<=15;m++){let best=Infinity;for(let mask=0;mask<2**m;mask++){let s=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){let a=(mask>>i)&1;if(a===((mask>>j)&1)&&a===((mask>>k)&1))s++}best=Math.min(best,s);binaryMasks++}if(best!==choose3(Math.floor(m/2))+choose3(Math.ceil(m/2)))throw Error("minimum");minima[m]=best}
 return {windows,triples,primeTests,sharp,strictImprovement,byM,byPower,sample,binaryMasks,minima};
}
console.log(JSON.stringify(audit(),null,2));
