const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a;};
const lcm=(a,b)=>a/gcd(a,b)*b;
const assert=x=>{if(!x)throw Error('check failed');};
function modpow(a,e,m){let r=1n;for(;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r;}
function phi(n){let a=n;for(let p=2n;p*p<=n;p++){if(n%p===0n){a-=a/p;while(n%p===0n)n/=p;}}return n>1n?a-a/n:a;}
const d=175n,j=23n,b=741521n,R=2889398129n,p=32055855449n,L=3240717480n,den=2n*d+1n,H=d*den*L*phi(L);
assert(L===lcm(17n*360360n,j*j)&&gcd(R,L)===1n&&p%L===R&&p>b);
for(let i=2n;i*i<=p;i++)assert(p%i!==0n);
for(const h of [0n,1n,2n,7n,23n]){const B=b+H*h,k=B**d+j,e=(k+2n)/den-1n;assert(B%2n===1n&&e>0n&&e%d===0n&&den*(e+1n)===k+2n);assert((modpow(4n,d,L)*modpow(R,e,L)+k)%L===0n&&e%phi(L)===66645685n);}
let checks=0,cases=0,quotients=0;
for(const chain of [[3],[7],[3,3],[3,5],[5,7],[3,3,3],[5,5,7],[7,3,5]])for(let x=2n;x<14n;x++)for(let y=1n;y<x;y++){
 if(gcd(x,y)!==1n)continue;
 let X=x,Y=y;const factors=[x+y],powers=[];
 for(const l of chain){const ell=BigInt(l);let V=0n;for(let k=0n;k<ell;k++)V+=(k%2n?-1n:1n)*X**(ell-1n-k)*Y**k;
 assert(V*(X+Y)===X**ell+Y**ell&&gcd(V,X+Y)===gcd(ell,X+Y));assert(V%ell!==0n||V%(ell*ell)!==0n);const D=V/gcd(ell,V);assert(factors.every(F=>gcd(D,F)===1n)&&V>=(X-Y)**(ell-1n));factors.push(D);powers.push([ell,V]);X=X**ell;Y=Y**ell;checks++;}
 const m=X+Y;cases++;for(let a=1n;a<=30n;a++){if(m%a!==0n||factors[0]<=a||powers.some(([ell,V])=>V<=ell*a))continue;assert(factors.every(F=>gcd(F,m/a)>1n));quotients++;}}
console.log(JSON.stringify({d:Number(d),j:Number(j),b:Number(b),R:Number(R),p:Number(p),L:Number(L),H:String(H),phi:Number(phi(L)),lower:32,budget:25,period_checks:5,cases,factor_checks:checks,quotient_checks:quotients}));
