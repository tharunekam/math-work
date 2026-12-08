function replay(){
 const W=360360,L=2*W,S=[1,2,3,4,5,6,8,9,10,12,18,20,24];
 const prime=n=>{if(n<2)return false;for(let k=2;k*k<=n;k++)if(n%k===0)return false;return true};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const mod=(a,p)=>(a%p+p)%p;
 const power=(a,b,p)=>{let z=1;for(;b;b=Math.floor(b/2),a=a*a%p)if(b%2)z=z*a%p;return z};
 const ds=new Set();for(let k=1;k*k<=L;k++)if(L%k===0){ds.add(k);ds.add(L/k)}
 const P=[...ds].map(k=>k+1).filter(p=>p>13&&prime(p)).sort((a,b)=>a-b);
 const flags=(x,p)=>{let s=new Set(S.map(j=>j%p));return [s.has(mod(x-1,p)),s.has(mod(x-2,p))]};
 let N=1n;for(const p of P)N*=BigInt(p-1);
 const rows=[];
 for(let d=1;d<=16;d++){
  let old=Array(d+1).fill(0n);old[0]=1n;
  let dp=Array.from({length:d+1},()=>Array(4).fill(0n));dp[0][0]=1n;
  for(const p of P){
   const g=gcd(d,p-1),c=[0,0,0,0,0], targets=new Set([...S.map(j=>(j+1)%p),...S.map(j=>(j+2)%p),15%p,17%p]);
   for(const x of targets){if(!x||power(x,(p-1)/g,p)!==1)continue;const [a,b]=flags(x,p);if(a&&b)c[2]+=g;else if(a)c[1]+=g;else if(x===15%p)c[3]+=g;else if(x===17%p)c[4]+=g}
   c[0]=p-1-c[1]-c[2]-c[3]-c[4];
   const [neutral,must,dead,a,b]=c.map(BigInt);
   old=old.map((v,i)=>v*(neutral+a+b)+(i?old[i-1]*must:0n));
   const nxt=Array.from({length:d+1},()=>Array(4).fill(0n));
   for(let k=0;k<=d;k++)for(let mask=0;mask<4;mask++){
    let v=dp[k][mask];nxt[k][mask]+=v*neutral;
    if(k<d)nxt[k+1][mask]+=v*must;
    let ka=k+Number(!!(mask&1)),kb=k+Number(!!(mask&2));
    if(ka<=d)nxt[ka][mask|1]+=v*a;
    if(kb<=d)nxt[kb][mask|2]+=v*b;
   }
   dp=nxt;
  }
  const oldn=old.reduce((a,b)=>a+b,0n),newn=dp.flat().reduce((a,b)=>a+b,0n);
  rows.push({d,single_survivors:String(oldn),joint_survivors:String(newn),additional_excluded:String(oldn-newn)});
 }
 const ell=1028462394961;if(!prime(ell)||ell%L!==1)throw Error("seed");
 const mandatory=[],dead=[];
 for(const p of P){const [a,b]=flags(ell%p,p);if(a&&b)dead.push(p);else if(a)mandatory.push(p)}
 if(dead.length||mandatory.length>1)throw Error("single failure");
 return {prime_count:P.length,total:String(N),rows,seed:{ell,trial_division_through:Math.floor(Math.sqrt(ell)),mandatory,A14:P.filter(p=>ell%p===15%p),A16:P.filter(p=>ell%p===17%p)}};
}
console.log(JSON.stringify(replay()));
