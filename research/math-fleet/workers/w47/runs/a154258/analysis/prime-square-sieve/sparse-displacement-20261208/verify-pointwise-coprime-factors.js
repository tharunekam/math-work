"use strict";
function integerParts(roots) {
  const gcd=(x,y)=>{if(x<0n)x=-x;if(y<0n)y=-y;while(y){[x,y]=[y,x%y]}return x};
  const pow=(a,e,p)=>{let x=1n;for(;e;e>>=1n,a=a*a%p)if(e&1n)x=x*a%p;return x};
  const results=[];
  for(const root of roots){
    const m=BigInt(root.m),square=m*m,B=BigInt(root.B),Q=BigInt(root.Q),P=1n<<BigInt(root.a),k=BigInt(root.k);
    if(!(0n<k&&k<P&&(k&1n)&&k*P+1n===m&&pow(BigInt(root.w),(m-1n)/2n,m)===m-1n))throw Error("root");
    const f=[0n,1n];while(f.at(-1)<=2n*B)f.push(f.at(-1)+f.at(-2));
    const H=new Map();
    for(let s=2;s<f.length;s++)for(let t=2;t<f.length;t++){
      const h=f[s]+f[t]**2n;if(h>2n*B)break;if(((f[s]|f[t])&1n)&&!H.has(h))H.set(h,[s,t]);
    }
    const offsets=[...H.keys()].filter(u=>u<=B).sort((a,b)=>a<b?-1:1);if(offsets.length!==root.targets)throw Error("different inputs");
    const rows=[];
    for(const u of offsets){
      const n=square+u,ss=[...H.keys()].filter(h=>h!==u&&(h-u)%2n===0n&&h<=u+B);
      const residuals=ss.map(h=>n-h);
      const product=residuals.reduce((a,b)=>a*b,1n);
      let privateProduct=1n,largestDiscard=0n,smallest=null,rough7=0,rough29=0;
      const certificates=[];
      for(let i=0;i<ss.length;i++){
        const h=ss[i],r=residuals[i],d=gcd(r,Q);
        if(!(d>1n&&d<r&&r%d===0n&&r%2n===1n&&r!==square))throw Error("missing composite witness");
        let differences=1n;for(let j=0;j<ss.length;j++)if(j!==i)differences*=ss[j]-h;
        const G=gcd(r,product/r),byDiff=gcd(r,differences);
        if(G!==byDiff||G>(2n*B)**BigInt(ss.length-1))throw Error("overlap bound");
        const C=r/G;
        if(C<=1n||gcd(C,privateProduct)!==1n||G*C!==r)throw Error("large disjoint cofactor");
        privateProduct*=C;largestDiscard=G>largestDiscard?G:largestDiscard;smallest=smallest===null||C<smallest?C:smallest;
        if(gcd(C,210n)===1n)rough7++;if(gcd(C,6469693230n)===1n)rough29++;
        certificates.push([String(h),String(d),String(G)]);
      }
      rows.push({u:String(u),alternatives:ss.length,source:H.get(u),
        largest_common_part:String(largestDiscard),least_private_part_digits:smallest.toString().length,
        cofactors_coprime_to_first_4_primes:rough7,cofactors_coprime_to_first_10_primes:rough29,
        shift_block_h_proper_divisor_and_gcd:certificates});
    }
    results.push({B:root.B,root_digits:root.digits,inputs:rows.length,
      residual_count_including_occurrences:rows.reduce((a,b)=>a+b.alternatives,0),
      alternatives_per_input_range:[Math.min(...rows.map(v=>v.alternatives)),Math.max(...rows.map(v=>v.alternatives))],
      least_private_part_digits:Math.min(...rows.map(v=>v.least_private_part_digits)),rows});
  }
  return results;
}
if(typeof module!=="undefined")module.exports={integerParts};
