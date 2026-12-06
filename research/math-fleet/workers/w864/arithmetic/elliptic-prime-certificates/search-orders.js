'use strict';
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
function mod(a,n){let r=a%n;return r<0n?r+n:r;}
function pow(a,k,n){let x=1n;for(a=mod(a,n);k;k>>=1n,a=a*a%n)if(k&1n)x=x*a%n;return x;}
function sqrt(n){if(n<=0n)return 0n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
function root(a,p){
 a=mod(a,p);if(!a)return 0n;
 if(p%4n===3n){const r=pow(a,(p+1n)/4n,p);return r*r%p===a?r:null;}
 if(pow(a,(p-1n)/2n,p)!==1n)return null;
 let d=p-1n,s=0;while(!(d&1n)){d>>=1n;s++;}
 let z=2n;while(pow(z,(p-1n)/2n,p)===1n)z++;
 let c=pow(z,d,p),t=pow(a,d,p),x=pow(a,(d+1n)/2n,p);
 while(t!==1n){let i=0,v=t;while(v!==1n&&i<s){v=v*v%p;i++;}if(i>=s)return null;const b=pow(c,1n<<BigInt(s-i-1),p);x=x*b%p;c=b*b%p;t=t*c%p;s=i;}return x;
}
function probably(n){if(n<2n)return false;let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}
 for(let a of [2n,3n,5n,7n,11n]){if(n===a)continue;if(n%a===0n)return false;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let pass=false;for(let i=1;i<s;i++){x=x*x%n;if(x===n-1n){pass=true;break;}}if(!pass)return false;}return true;
}
function primesUpTo(n){const v=new Uint8Array(n+1),ps=[];for(let i=2;i<=n;i++)if(!v[i]){ps.push(BigInt(i));for(let j=i*i;j<=n;j+=i)v[j]=1;}return ps;}
function representation(n,d){
 const D=BigInt(d),r=root(-D,n);if(r===null)return null;
 const target=4n*n;
 for(const start of [r,n-r])for(let j=0n;j<4n;j++){
   let a=target,b=start+j*n;if((b*b+D)%4n||b>target/2n)continue;
   while(b*b>target){const t=a%b;a=b;b=t;}
   const diff=target-b*b;if(diff%D)continue;
   const y=sqrt(diff/D);if(y>0n&&y*y*D===diff&&b>0n)return [b,y];
 }
 return null;
}
function discriminant(d){if(d%4!==3&&d%4!==0)return false;if(d%4===0 && ![1,2].includes((d/4)%4))return false;
 const m=d%4===0?d/4:d;for(let k=2;k*k<=m;k++)if(m%(k*k)===0)return false;return true;}
function children(n,small,limit=4000){
 let options=[],last=0;
 for(let d=3;d<=limit;d++){
  if(!discriminant(d))continue;const sol=representation(n,d);if(!sol)continue;
  const traces=[sol[0],-sol[0]];
  if(d===3){for(let a of [sol[0]+3n*sol[1],sol[0]-3n*sol[1]])if(a%2n===0n)traces.push(a/2n,-a/2n);}
  if(d===4)traces.push(2n*sol[1],-2n*sol[1]);
  for(let t of new Set(traces)){
   const m=n+1n-t;let q=m;for(let p of small){while(q%p===0n)q/=p;if(p*p>q)break;}
   if(q>=n||q*q<=n||!probably(q))continue;
   const v=q*q+6n*q+1n-n;if(v<=0n||v*v<=16n*q*(q+1n)**2n)continue;
   options.push({n:String(n),d,t:String(t),s:String(m/q),q:String(q)});last=d;
  }
  if(options.length>=3||options.length&&d>=Math.max(120,last*1.8))break;
 }
 return options.sort((a,b)=>BigInt(a.q)<BigInt(b.q)?-1:1);
}
function chain(n,small,limit=4000,seen=new Set()){
 if(n<100000000n){for(let i=2n;i*i<=n;i++)if(n%i===0n)throw Error('composite leaf');return [];}
 if(seen.has(n.toString()))return null;seen.add(n.toString());
 for(const opt of children(n,small,limit)){const tail=chain(BigInt(opt.q),small,limit,seen);if(tail)return [opt,...tail];}
 return null;
}
module.exports={gcd,mod,pow,sqrt,root,probably,primesUpTo,representation,children,chain};
