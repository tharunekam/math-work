"use strict";

// Every interval [lo,hi] has exact integral endpoints with denominator S.
// All operations below have nonnegative operands.
const S=10n**70n;
const ceil=(a,b)=>(a+b-1n)/b;
const integer=n=>[BigInt(n)*S,BigInt(n)*S];
const rational=(n,d)=>[S*BigInt(n)/BigInt(d),ceil(S*BigInt(n),BigInt(d))];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const mul=(a,b)=>[a[0]*b[0]/S,ceil(a[1]*b[1],S)];
const div=(a,b)=>[a[0]*S/b[1],ceil(a[1]*S,b[0])];
function power(a,n){let z=integer(1);for(let j=0;j<n;j++)z=mul(z,a);return z;}
function root(a,k) {
  function floorRoot(x){let lo=0n,hi=S*(x/S+2n),z=x*S**BigInt(k-1);
    while(hi-lo>1n){const m=(lo+hi)/2n;if(m**BigInt(k)<=z)lo=m;else hi=m;}return lo;}
  return [floorRoot(a[0]),floorRoot(a[1])+1n];
}
function betaReciprocalInteger(k) {
  // B(1/k,1/k)=2k*2^(-1/k)*integral_0^1 (1-u^k/2)^(-(k-1)/k) du.
  let c=integer(1), sum=integer(0);const terms=160;
  for(let j=0;j<terms;j++) {
    sum=add(sum,mul(c,rational(1,k*j+1)));
    c=mul(c,rational(k*j+k-1,2*k*(j+1)));
  }
  // The binomial coefficients before the factor 2^(-j) are at most 1.
  sum[1]+=ceil(S,2n**BigInt(terms-1));
  return div(mul(integer(2*k),sum),root(integer(2),k));
}
function expPositive(x){
  const y=div(x,integer(64));
  if(y[1]>=S)throw Error("range reduction failed");
  let term=integer(1),sum=integer(1);
  for(let j=1;j<=80;j++){term=div(mul(term,y),integer(j));sum=add(sum,term);}
  sum[1]+=2n*term[1]; // Tail from degree 81 onward is ≤ twice degree 80.
  for(let j=0;j<6;j++)sum=mul(sum,sum);
  return sum;
}
function display(a){
  function decimal(x){const s=String(x).padStart(71,"0");return s.slice(0,-70)+"."+s.slice(-70);}
  return a.map(decimal);
}
function verify(){
  const B4=betaReciprocalInteger(4),B3=betaReciprocalInteger(3),one=integer(1);
  const C=div(mul(B4,B4),integer(54)),cap=rational(51,50),h=rational(23,25);
  const k=rational(73,2), e=expPositive(one);
  const attenuation=div(one,expPositive(div(mul(integer(108),cap),mul(h,B3))));
  const v=div(attenuation,mul(integer(16),mul(power(e,2),power(k,2))));
  const meanGain=mul(C,mul(v,add(integer(2),v)));
  const meanLower=add(C,meanGain);
  const varianceGain=div(mul(power(C,3),mul(root(C,2),attenuation)),
                         mul(integer(2),mul(power(cap,2),mul(root(cap,2),mul(e,power(k,2))))));
  const ceilingLower=add(C,varianceGain);
  if(meanLower[1]>=cap[0]||ceilingLower[1]>=cap[0])throw Error("wrong threshold branch");
  if(meanGain[0]<=S/(10n**15n)||varianceGain[0]<=S/(10n**14n))
    throw Error("strict numerical improvement failed");
  let term=one, sum=integer(0);
  for(let j=0;j<110;j++) {
    sum=add(sum,term);
    term=mul(term,rational((2*j+1)**2,(4*j+3)*(4*j+5)));
  }
  sum[1]+=2n*term[1]; // Subsequent exact ratios are <1/4.
  const pairModel=mul(rational(4,3),mul(sum,sum)), pairCeiling=rational(1551,1000);
  const att=div(one,expPositive(div(mul(integer(108),pairCeiling),mul(h,B3))));
  // rho >= 49/162. The L1 Jensen coefficient is 3*rho/32.
  const pairExtra=div(mul(rational(147,5184),att),mul(power(e,2),power(k,2)));
  const pairGain=mul(pairModel,mul(pairExtra,add(integer(2),pairExtra)));
  const pairLower=add(pairModel,pairGain);
  if(pairLower[1]>=pairCeiling[0]) throw Error("pair ceiling branch");
  return {nonproduct_model:display(pairModel),nonproduct_cap_free_increment:display(pairGain),
          nonproduct_cap_free_lower:display(pairLower), scaling_denominator:String(S), h:"23/25", outer_ceiling:"51/50",
          beta_quarter:display(B4),beta_third:display(B3),homogeneous_constant:display(C),
          cap_free_mean_increment:display(meanGain),cap_free_mean_lower:display(meanLower),
          limsup_increment:display(varianceGain),limsup_lower:display(ceilingLower)};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
