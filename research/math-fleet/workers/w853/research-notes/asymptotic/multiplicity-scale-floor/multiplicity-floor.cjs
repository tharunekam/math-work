"use strict";
function verify() {
  const n = 21n, n2 = n*n, s = 1000000000n, step = 10000n;
  const floor = (a,b)=>a/b, ceil=(a,b)=>(a+b-1n)/b;
  const base = floor(s*(n2-1n),4n*n2);
  const upperC=ceil(4n*s*n2,n2-1n);
  if(s*s/(4n*upperC)-ceil(upperC,4n*n2)<60000000n)throw Error("initial row mean");
  if (!(s/4n-ceil(upperC**2n,4n*n2*s)>240000000n)) throw Error("lower t");
  let minSq={num:1n,den:1n},where=[], impossible=0, possible=0, maxPass=0;
  for(let lo=240000000n;lo<391000000n;lo+=step) {
    const hi=lo+step;
    let L=60000000n,exclude=false,pass=0;
    for(;pass<100;pass++){
      if(hi<L||lo>s-L|| 2n*L>=s){exclude=true;break;}
      if(hi*(s-base)<L*(s-L)){exclude=true;break;}
      const m=floor(lo*s,s-L), M=ceil(hi*s,L);
      if(m>s||M<s){exclude=true;break;}
      if(m===s||M===m){break;}
      const gap=M-m;
      const next=floor(m*base,s)+floor((s-m)**2n,4n*gap)-ceil(gap,4n*n2);
      if(next<=L) break;
      L=next;
    }
    if(exclude){impossible++;continue;}
    possible++;if(pass>maxPass)maxPass=pass;
    const num=lo*s,den=(s-L)**2n;
    if(64n*num<=25n*den)throw Error("floor 5/8, lower endpoint "+lo+" at L="+L);
    if(num*minSq.den<minSq.num*den){minSq={num,den};where=[lo,hi,L];}
  }
  if(391n*64n<=25000n)throw Error("large t");
  return {orders:"n>=21", bins:possible+impossible, possible,excluded:impossible,maxPass,grid:Number(s),where:where.map(String),floorSquaredNumerator:String(minSq.num),floorSquaredDenominator:String(minSq.den),threshold:"5/8"};
}
if(typeof module!=="undefined"){module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));}
