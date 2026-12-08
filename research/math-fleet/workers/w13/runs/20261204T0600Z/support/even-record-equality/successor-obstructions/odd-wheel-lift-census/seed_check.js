const ell=88191605502001n,B=29n,L=720720n,Q=43286443200n;
function prime(p){if(p<2n)return false;for(let k=2n;k*k<=p;k++)if(p%k===0n)return false;return true;}
function modpow(b,e,m){let a=1n;for(;e;e>>=1n,b=b*b%m)if(e&1n)a=a*b%m;return a;}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a;}
const P=[];for(let p=17n;p<=L+1n;p++)if(L%(p-1n)===0n&&prime(p))P.push(p);
if(!prime(ell)||ell%L!==1n||ell%29n!==17n||ell%31n!==17n||!prime(B))throw Error('seed');
if(modpow(B,ell-1n,Q)!==1n)throw Error('lift');
let hits={};for(let j=1n;j<=24n;j++)for(let p of P)if((modpow(B,ell-1n,p)+ell-2n-j)%p===0n){(hits[String(j)]??=[]).push(Number(p));}
for(let [m,p,e] of [[64n,2n,16n],[27n,3n,18n],[25n,5n,20n],[49n,7n,42n],[121n,11n,110n],[169n,13n,156n]]){
 if(L%e!==0n)throw Error('period');for(let b=0n;b<m;b++)if(b%p!==0n&&modpow(b,e,m)!==1n)throw Error('unit table');
}
console.log(JSON.stringify({ell:String(ell),trial_limit:9391038,prime:true,P_count:P.length,base:Number(B),unit_tables:true,hits}));
