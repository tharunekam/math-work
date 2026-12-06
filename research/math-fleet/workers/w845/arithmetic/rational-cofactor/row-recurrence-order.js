"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function phi(n){let r=n;for(let p=2;p*p<=n;p++)if(n%p===0){r-=r/p;while(n%p===0)n/=p;}return n>1?r-r/n:r;}
function primes(n){const ps=[];for(let p=2;p*p<=n;p++)if(n%p===0){ps.push(p);while(n%p===0)n/=p;}if(n>1)ps.push(n);return ps;}
function valuation(n,p){let c=0;while(n%p===0){n/=p;c++;}return c;}
function possible(a,b,T){let L=a/gcd(a,b)*b;if(L%T)return false;
 return primes(L).every(p=>{const u=valuation(a,p),v=valuation(b,p),t=valuation(T,p);
  return u!==v ? t===Math.max(u,v) : t<=u && !(p===2&&u>0&&t===u);});
}
function scan(r){
 const T=10080,list=[];
 for(let k=1;k<=9;k++)for(let n=1;n<=2*r*r;n++){
  if(phi(n)+((n&(n-1))?1:0)>r)continue;
  for(let q=1;q<=k*n;q++)if(q/gcd(q,k)===n)list.push({k,input:n,product:q});
 }
 const pairs=[];
 for(let i=0;i<list.length;i++)for(let j=i;j<list.length;j++)
  if(possible(list[i].product,list[j].product,T))pairs.push([list[i],list[j]]);
 return {r,slots:list.length,pairs};
}
module.exports={scan,possible,phi};