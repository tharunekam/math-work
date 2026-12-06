function pellFamilies(L,per){
 const all=[];
 for(let lambda=2;lambda<=L;lambda++){const mu=lambda*lambda-1,d=lambda%2?2:1,mod=BigInt(mu/(d*d));
  let prev=0n,h=1n,k=1,count=0;while(count<per&&k<=4*mu*per+4){if((h+1n)%mod===0n){all.push({lambda,k,h:h.toString()});count++;}const x=2n*BigInt(lambda)*h-prev;prev=h;h=x;k++;}
  if(count!==per)throw Error('Pell coverage');}
 return all;
}
function jointLiftSieve(lambda,height,M,pmax){
 const h=BigInt(height),mu=lambda*lambda-1;
 const mod=(i,p)=>{const x=i%p;return x>=0?x:x+p;};
 const gcd=(x,y)=>{while(y){const t=x%y;x=y;y=t;}return x;};
 const g=gcd(M,Number(h%BigInt(M))),rows=[],start=[],primes=[];
 for(let j=0;j<M;j++)if(mod(4*((j+1)%g)*((j+1-lambda)%g),g)===0)start.push(j);
 let active=start;
 for(let p=3;p<=pmax&&active.length;p+=2){
  let prime=true;for(let a=3;a*a<=p;a+=2)if(p%a===0){prime=false;break;}if(!prime||mu%p===0)continue;
  const H=Number(h%BigInt(p)),N=mod(2*H+1,p),dp=mod(2*H+2,p),ep=mod(2*H,p),l=mod(lambda,p),half=(p+1)/2;
  const sqrt=new Uint8Array(p);for(let v=0;v<p;v++)sqrt[v*v%p]=1;
  let s=mod(N*l-dp,p),t=mod(ep*l-N,p);const s0=s,t0=t,allowed=[];
  do{const u=mod(1+(l-1)*H*mod(s-l-2,p)*half,p),v=mod(1+(l+1)*H*mod(s-l+2,p)*half,p);
    allowed.push(sqrt[u]&&sqrt[v]?1:0);
    const y=mod(N*s+dp*t,p);t=mod(ep*s+N*t,p);s=y;
    if(allowed.length>4*p+4)throw Error('Unexpected cycle');
  }while(s!==s0||t!==t0);
  if(M%allowed.length)continue;
  const old=active.length;active=active.filter(j=>allowed[j%allowed.length]);
  if(old!==active.length)rows.push([p,allowed.length,old,active.length]);
 }
 return {lambda,height,kernelModulus:M,regularModulus:g,pmax,initial:start.length,remaining:active.length,residues:active,rows};
}function refineJoint(lambda,H,M,residues,limit=20000,pmax=12000){
 const h=BigInt(H),primes=[],small=new Uint8Array(Math.max(limit,pmax)+1);for(let i=2;i<small.length;i++)if(!small[i]){primes.push(i);for(let j=i*i;j<small.length;j+=i)small[j]=1;}
 const mod=(a,p)=>{const x=a%p;return x<0?x+p:x;};
 function pow(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
 function mul(x,y,p){return [(x[0]*y[0]+x[1]*y[2])%p,(x[0]*y[1]+x[1]*y[3])%p,(x[2]*y[0]+x[3]*y[2])%p,(x[2]*y[1]+x[3]*y[3])%p];}
 function step(B,S,T,e,p){for(;e;e=Math.floor(e/2)){if(e%2){const s=(B[0]*S+B[1]*T)%p;T=(B[2]*S+B[3]*T)%p;S=s;}B=mul(B,B,p);}return [S,T];}
 const details=[];
 for(const q of primes){if(q>limit)break;if(q===2||M%q===0||h%BigInt(q)!==0n)continue;
  const period=M*q, inv=pow(M%q,q-2,q),candidates=[];for(const r of residues)for(const root of new Set([q-1,mod(lambda-1,q)]))candidates.push(r+M*mod((root-r%q)*inv,q));
  let allowed=candidates;const logs=[];
  for(const p of primes){if(p>pmax||!allowed.length)break;if(p===2)continue;const H0=Number(h%BigInt(p)),l=lambda%p,N=(2*H0+1)%p,
   B=[N,(2*H0+2)%p,2*H0%p,N],S=mod(N*l-B[1],p),D=mod(B[2]*l-N,p),fixed=step(B,S,D,period,p);
   if(fixed[0]!==S||fixed[1]!==D)continue;
   const before=allowed.length;allowed=allowed.filter(j=>{const s=step(B,S,D,j,p)[0],half=(p+1)/2;
    const A=mod(1+((l-1)*H0%p)*mod(s-l-2,p)%p*half,p),C=mod(1+((l+1)*H0%p)*mod(s-l+2,p)%p*half,p);
    return (A===0||pow(A,(p-1)/2,p)===1)&&(C===0||pow(C,(p-1)/2,p)===1);});
   if(allowed.length!==before)logs.push([p,before,allowed.length]);
  }
  details.push({q,period,initial:candidates.length,remaining:allowed.length,logs});
  if(!allowed.length)return {closed:true,details};
 }
 return {closed:false,details};
}
export {pellFamilies,jointLiftSieve,refineJoint};
