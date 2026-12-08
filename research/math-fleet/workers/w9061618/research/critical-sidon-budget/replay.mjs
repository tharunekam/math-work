function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x){if(x*x>n||(x+1n)*(x+1n)<=n)throw Error('invalid root');return x}x=y}}
function rates(k){const K=BigInt(k),X=K*K,H=isqrt(2n*X*X)-X;return [H>8n*K?H-8n*K:0n,H>24n*K?H-24n*K:0n]}
const budgets=Array.from({length:1025},(_,k)=>rates(k));let pairs=0,hits=0,min=null,representative=null;
for(let k=32;k<=1024;k++){const [A,D]=budgets[k],X=BigInt(k*k);for(let s=32;s<=k;s++){pairs++;const B=budgets[s][0];if(BigInt(s*s)>A+B)continue;hits++;const margin=X+D-2n*(A+B);if(margin<0n)throw Error('collision bound');if(min===null||margin<min){min=margin;representative=[k,s]}}}
for(let k=64;k<=100000;k++){const K=BigInt(k),[L,D]=rates(k);if(L-D!==16n*K||2n*K+2n+D>L-13n*K)throw Error('finite-height surplus')}
const summary={height_pairs:pairs,collision_compatible_height_pairs:hits,smallest_observed_integer_slack:String(min),attained_at:representative,consecutive_exact_gap_checks:99937,maximum_height_for_gap:100000,method:'Integer square roots of 2*k^4 give the two exact floors without floating point.'};
console.log(JSON.stringify(summary,null,2));
