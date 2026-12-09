const fs=require('fs');
const input=JSON.parse(fs.readFileSync('residues.json','utf8'));
const J=1069, M=4*J+1, W=360360n;
const sieve=new Array(M+1).fill(true);sieve[0]=sieve[1]=false;
for(let i=2;i*i<=M;i++)if(sieve[i])for(let j=i*i;j<=M;j+=i)sieve[j]=false;
const primes=sieve.flatMap((v,i)=>v?[i]:[]);
function ok(x){if(!x)throw Error('certificate check failed')}
function e(p){return p===2?14:p===3?8:[5,7,11,13].includes(p)?5:p<37?3:2}
const N=x=>452n*(504n*x*x+1n)**2n+52n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function check(b){
 let i=0, counts=Array(J+1).fill(1), D=1n, tau=1, factors=[];
 const target=b===13?1080:1440;
 for(const p of primes){
  const l=BigInt(p), q=l**BigInt(e(p));let x;
  if(p<=J)x=BigInt(input[b][i++]);
  else for(x=1n;x<l;x++)if((504n*x*x+1n)%l&&(252n*x*x+1n)%l&&(N(x)%l===0n||N(x)%l>BigInt(J)))break;
  ok(x>0n&&x<q&&x%l!==0n&&(252n*x*x+1n)%l!==0n);
  const y=504n*x*x+1n;
  ok(p===13?y%13n===0n&&y%169n!==0n:y%l!==0n);
  const n=N(x);ok(n%gcd(q,W)===0n);if(p===17)ok(n%l===BigInt(b));
  // Count valuations by divisibility of successive powers, not repeated division.
  function vp(j){let power=l,a=0;while(power<=q&&(n-BigInt(j))%power===0n){a++;power*=l}return a}
  for(let j=1;j<=J;j++){
   const a=vp(j);ok(a<e(p));
   if(j===52)ok(a===({2:2,13:2,113:1}[p]||0));
   if(j===504)ok(a===({2:6,3:2,7:1,113:1}[p]||0));
   counts[j]*=a+1;
  }
  const a=vp(target);if(a){D*=l**BigInt(a);tau*=a+1;factors.push([p,a])}
 }
 ok(i===input[b].length&&primes.length===587);
 for(let j=1;j<=J;j++){
  counts[j]*=j===52?3:j===504?6:[165,1069].includes(j)?4:2;
  ok(counts[j]<=j+(j>52?1:2));
 }
 ok(counts[52]===54&&counts[504]===504&&2*tau>target+2);
 let hi=1n;while(N(hi)-BigInt(target)<=D*D)hi*=2n;
 let lo=0n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(N(mid)-BigInt(target)>D*D)hi=mid;else lo=mid}
 ok(N(hi)-BigInt(target)>D*D&&N(hi-1n)-BigInt(target)<=D*D);
 return {branch:b,checks:primes.length*J,minimum_earlier_slack:Math.min(...counts.slice(53).map((c,i)=>54+i-c)),selected_counts:[52,165,504,1069].map(j=>counts[j]),target,factors,D:String(D),tau_D:tau,threshold:Number(hi)};
}
console.log(JSON.stringify([check(13),check(15)]));
