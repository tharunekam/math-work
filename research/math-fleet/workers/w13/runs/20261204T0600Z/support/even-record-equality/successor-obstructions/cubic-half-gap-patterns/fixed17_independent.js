const W=360360,M=34*W;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function modpow(a,e,m){let x=1;while(e){if(e%2)x=x*a%m;a=a*a%m;e=Math.floor(e/2)}return x}
let memo=new Map;function tau(n){if(memo.has(n))return memo.get(n);let x=n,c=1;for(let p=2;p*p<=x;p++){let e=0;while(x%p===0){x/=p;e++}c*=e+1}if(x>1)c*=2;memo.set(n,c);return c}
let out={};for(const B of [42,154]){let row={paired_and_quotient_pass:0,paired_pass:0,rejected_11:0,seed:null,wheel:0};for(let a=1;a<W;a+=4){if(gcd(a,W)>1)continue;if((13*modpow(B,a+W-1,W)+2*(modpow(a,3,W)-1)+W)%W!==0)continue;for(let l=a;l<M;l+=W){if(gcd(l,M)>1)continue;let n=(13*modpow(B,l+M-1,M)+2*(modpow(l,3,M)-1)+M)%M;row.wheel++;let ok=true;for(let j=1;j<=2*tau(M)-3;j++){if(2*tau(gcd(Math.abs(n-j),M))>j+2){ok=false;break}}if(!ok)continue;row.paired_pass++;if(n%17===11){row.rejected_11++;continue}row.paired_and_quotient_pass++;if(row.seed===null)row.seed=l;}}out[B]=row}
console.log(JSON.stringify(out));
