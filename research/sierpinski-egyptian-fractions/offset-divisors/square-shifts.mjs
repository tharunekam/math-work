import { classify, divisors, gcd } from "./offset-groups.mjs";

const limits = [1,2,3,4,8,16,32];

function rational(rows,key) {
  let a=0n,b=1n;
  for(const row of rows) {
    const n=BigInt(row[key]),d=BigInt(row.units);
    a=a*d+b*n; b*=d;
    let g=a,h=b;
    while(h) [g,h]=[h,g%h];
    a/=g; b/=g;
  }
  return { numerator:String(a), denominator:String(b), decimal:Number(a)/Number(b) };
}

function squareProfile(m) {
  const B=(m+1)/5,ds=divisors(B),targets=new Map();
  for(const a of ds) for(const c of ds) {
    const t=(m-(5*(B/c)*a)%m)%m;
    if((a+c*t)%m!==0) throw Error("Invalid target at modulus "+m);
    targets.set(t,[a,c]);
  }
  const stat={m,scale:B,units:0,direct:0,square_only:0};
  for(const h of limits) stat["multiplicity_"+h]=0;
  for(let r=1;r<m;++r) {
    if(gcd(r,m)!==1) continue;
    ++stat.units;
    if(targets.has(r)) ++stat.direct;
    if(!targets.has(r) && targets.has(r*r%m)) ++stat.square_only;
    let power=1,first=0;
    for(let j=1;j<=2*limits.at(-1);++j) {
      power=power*r%m;
      if(targets.has(power)) {
        const [a,c]=targets.get(power);
        if((a+c*power)%m!==0) throw Error("Invalid power certificate");
        first=j; break;
      }
      if(power===1) break;
    }
    if(first) for(const h of limits) if(first<=2*h) ++stat["multiplicity_"+h];
  }
  const earlier=classify(m);
  if(stat.units!==earlier.units || stat.direct!==earlier.direct ||
     stat.multiplicity_1!==stat.direct+stat.square_only || stat.multiplicity_32>earlier.growth) {
    throw Error("Inconsistent with independently verified cyclic-subgroup classification");
  }
  return stat;
}

function analyzeSquares() {
  const rows=divisors(278460).filter(t=>t%5===0).map(t=>squareProfile(t-1));
  const sums=key=>rows.reduce((sum,row)=>sum+row[key],0);
  return {offsets:rows.length,old_single_classes:sums("direct"),gained_single_classes:sums("square_only"),
    offsets_improved:rows.filter(row=>row.square_only>0).length,
    thresholds:limits.map(h=>({multiplicity:h,positive_classes:sums("multiplicity_"+h),sum_of_proportions:rational(rows,"multiplicity_"+h)})),
    rows};
}

console.log(JSON.stringify(analyzeSquares(),null,2));
