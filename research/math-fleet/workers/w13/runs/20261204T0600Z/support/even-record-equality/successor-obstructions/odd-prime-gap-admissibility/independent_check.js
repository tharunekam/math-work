function check(){
 const assert=(b)=>{if(!b)throw new Error("failed")};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const prime=n=>{if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true};
 const counts=Array(10001).fill(0);
 for(let d=1;d<=10000;d++)for(let m=d;m<=10000;m+=d)counts[m]++;
 const strip=(x,q)=>{let e=0;while(x%q===0n){x/=q;e++}return [x,e]};
 let profile_checks=0,power_checks=0,qs=[];
 for(let q=5n;q<=101n;q+=2n){
   if(!prime(q))continue;
   qs.push(Number(q));
   const a=(q-1n)/2n,k=2n*q,d=2n*q**a;
   for(let j=1n;j<=10000n;j++){
     const [u]=strip(j,q),[,e]=strip(j+d-k,q);
     const t=2*(e+1)*counts[Number(u)];
     assert(t<=Number(j+2n));
     if(j>k)assert(t<=Number(j));
     if(j===k)assert(t===Number(k+2n));
     profile_checks++;
   }
   for(let h=2n;h<=200n;h++){
     assert(48n*(h+2n)**2n<=q*q*(q**h+6n));power_checks++;
   }
 }
 const p=200845103659n,n=50n*p+10n,r=n-10n,M=9009000n,U=72072n;
 assert(prime(p)&&n===10042255182960n&&n%360360n===0n&&n%U===0n&&(n+40n)%125n===0n);
 const extra=[19n,23n,29n,31n];
 assert(extra.every(q=>prime(q)&&(r-1n)%q===0n)&&2**extra.length>13);
 const tau=m=>{let t=0;for(let d=1n;d*d<=m;d++)if(m%d===0n)t+=d*d===m?1:2;return t};
 for(let j=1n;j<=10000n;j++){
   const t=2*tau(gcd(n-j,M));assert(t<=Number(j+2n));if(j>10n)assert(t<=Number(j));
 }
 return {profile_checks,power_checks,qs,p:p.toString(),n:n.toString(),r:r.toString(),gcd_checks:10000,extra:extra.map(String),lower_tau:16,prime_trial_division:true};
}

console.log(JSON.stringify(check(),null,2));
