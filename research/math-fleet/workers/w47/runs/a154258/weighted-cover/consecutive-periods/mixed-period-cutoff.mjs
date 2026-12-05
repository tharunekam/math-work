// Exhaustive integer certificate for the upper mass of mixed Fibonacci periods.
const S=1n<<96n;
const ceil=(a,b)=>(a+b-1n)/b;
const lg=n=>BigInt(n.toString(2).length-1);
function icbrt(n){
 let r=1n<<((lg(n)+3n)/3n);
 for(;;){const next=(2n*r+n/(r*r))/3n;if(next>=r)return r;r=next;}
}
function maxPrimeCount(d){
 const m=lg(d);let lo=0n,hi=d;
 while(lo+1n<hi){
  const k=(lo+hi)/2n;
  if(60n*k*(m+lg(k)-4n)<=180n+7n*d)lo=k;else hi=k;
 }
 return lo;
}
function audit(cut){
 const tailBound=24000n*(S/(1n<<60n));
 let sum=tailBound,total=0,small=0,largest=0n,leastAbove=null;
 for(let a=2;a<=180;a++)for(let b=2;b<=120;b++){
   const d=(1n<<BigInt(a))*3n**BigInt(b);
   if(d<=cut){small++;if(d>largest)largest=d;continue}
   if(leastAbove===null||d<leastAbove)leastAbove=d;
   const count=maxPrimeCount(d);
   const root=icbrt(d);if(root**3n>d||(root+1n)**3n<=d)throw Error("integer cube root");
   sum+=ceil(86n*count*S,d*root)+ceil(144n*(13n+lg(d))*S,d);
   total++;
 }
 const baseNum=47276155275429431n*959971429n;
 const baseDen=(1n<<60n)*6198845922n;
 if(sum*baseDen>=baseNum*S)throw Error("inconclusive threshold");
 return {D_at_most:cut.toString(),periods_below_or_at_threshold:small,largest_included:String(largest),least_excluded:String(leastAbove),enumerated_high:total,axes_inclusive:[180,120],upper_units_2_to_minus_96:String(sum),unscanned_tail_units:String(tailBound),base_fraction:[String(baseNum),String(baseDen)],remaining_positive_numerator:String(baseNum*S-sum*baseDen),remaining_denominator:String(S*baseDen)};
}

console.log(JSON.stringify(audit(13759414272n),null,2));
