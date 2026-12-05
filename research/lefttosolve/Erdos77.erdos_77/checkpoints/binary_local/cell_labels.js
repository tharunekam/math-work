// Sufficient finite bounds for arbitrary per-cell labels; all inequalities use integers.
"use strict";
function choose(n,t) {
  n=BigInt(n); t=BigInt(t);
  if(t<0n||t>n)return 0n;
  if(n-t<t)t=n-t;
  let a=1n;
  for(let i=1n;i<=t;i++)a=a*(n-t+i)/i;
  return a;
}
function certificate(k,t=42n) {
  k=BigInt(k);
  const s=(2n*k+t-1n)/t;
  const N=k*(2n**((k-6n)/2n));
  const A=choose(k+t-2n,t-1n);
  if(t!==42n||k>21n*s||22n**22n>=60n*21n**21n)throw Error("binomial cap");
  const B=60n**s;
  const penalty=choose(A,t)*(B+(t-1n)*s+A+2n*t);
  // N >= (4q)^(t+1)*penalty implies each needed fiber/double-count bound.
  let lo=-1n,hi=k;
  while(hi-lo>1n) {
    const u=(hi+lo)/2n;
    if((1n<<((u+2n)*(t+1n)))*penalty<=N)lo=u;else hi=u;
  }
  return {k:String(k),t:String(t),s:String(s),N_lower_bit_length:N.toString(2).length,
    off_diagonal_A: String(A),B_upper:"60^"+s,covering_cost_bit_length:choose(A,t).toString(2).length,
    largest_certified_log2_q:String(lo),possible_labels_if_avoidance:lo<0n?"certificate inconclusive":"more than 2^"+lo};
}
const results=[2048n,8192n,65536n,131072n,262144n,524288n,1000000n,2000000n].map(k=>certificate(k));
console.log(JSON.stringify({description:"Conditional finite comparisons at the classical first-moment seed order k*2^floor((k-6)/2). The cell label is arbitrary on the grid.",results},null,2));
