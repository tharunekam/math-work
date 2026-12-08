'use strict';

function check(p,msg) { if(!p) throw Error(msg); }
function binom(n,k) {
  let z=1n;
  for(let i=1;i<=k;i++) z=z*BigInt(n-i+1)/BigInt(i);
  return z;
}
function pop(q) { let s=0; while(q){s++;q&=q-1;} return s; }
function coefficients(s,d) {
  const c=Array(d+1).fill(0n);
  for(let j=1;j<=d;j++) {
    const u=(j%2 ? 1n : -1n)*(1n<<BigInt(j-1));
    for(let h=0;h<=j;h++) c[h]+=u*binom(-s,j-h);
  }
  if(s%2){for(let h=0;h<=d;h++) c[h]=-c[h];c[0]++;}
  return c;
}
function evaluate(c,z) {return c.reduce((a,q,h)=>a+q*binom(z,h),0n);}
function parityAudit() {
  let windows=0,values=0,fieldAgreements=0;
  for(let D=0;D<=26;D++)for(let s=0;s<=D;s++)for(let d=0;s+d<=D;d++) {
    const c=coefficients(s,d);windows++;
    for(let z=0;z<=D;z++) {
      const p=evaluate(c,z);values++;
      if(z<s||z>s+d)continue;
      const b=BigInt(z%2);check(p===b,'integer interpolant');
      for(const field of [2n,3n,5n,7n,11n]){check((p-b)%field===0n,'prime reduction');fieldAgreements++;}
    }
  }
  return {windows,polynomial_values:values,confirmed_prime_reductions:fieldAgreements};
}
function maskAudit() {
  let supportEntries=0,shifts=0,matched=0,inconsistent=0;
  for(let D=1;D<=4;D++) {
    const n=2**D,s=Math.floor(D/4),d=Math.max(1,Math.floor(D/2));
    const c=coefficients(s,d),zval=Array.from({length:D+1},(_,z)=>Number(evaluate(c,z)));
    const coeff=Array.from({length:n},(_,w)=>Number(c[pop(w)]||0n));
    for(let x=0;x<n;x++)for(let y=0;y<n;y++) {
      let t=0;for(let w=0;w<n;w++)if((w&x)===w&&(w&y)===w)t+=coeff[w];
      check(t===zval[pop(x&y)],'integer rank-one expansion');supportEntries++;
    }
    for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let x=0;x<n;x++)for(let y=0;y<n;y++) {
      const z=pop((x^a)&(y^b)), r=pop(x&b)%2, t=(pop(a&y)+pop(a&b))%2;
      const w=t+(1-2*t)*(r+(1-2*r)*zval[z]),bit=pop(x&y)%2;
      if(z>=s&&z<=s+d){ check(w===bit,'undo two XOR shifts');matched++; }
      if(w!==bit)inconsistent++;shifts++;
    }
  }
  return {expanded_entries:supportEntries,toggle_checks:shifts,central_window_agreements:matched,on_or_off_window_disagreements:inconsistent};
}
function entropyGuards() {
  // Verify 2 H_2(2/b) + H_2(c/d) < 1 using integer powers only.
  const output=[];
  for(const [b,c,d] of [[512,1,3],[176,1,4],[4096,2,5],[64,1,8]]) {
    const B=BigInt(b),C=BigInt(c),D=BigInt(d);
    const lhs=B**(2n*B*D)*D**(D*B);
    const rhs=2n**(B*D+4n*D)*(B-2n)**(2n*(B-2n)*D)*C**(C*B)*(D-C)**((D-C)*B);
    check(lhs<rhs,'entropy margin');output.push({rank_denominator:b,error_numerator:c,error_denominator:d});
  }
  return output;
}
console.log(JSON.stringify({interpolation:parityAudit(),masked_factorization:maskAudit(),entropy_guards:entropyGuards()},null,2));
