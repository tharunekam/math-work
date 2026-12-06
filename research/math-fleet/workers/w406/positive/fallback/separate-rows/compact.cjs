"use strict";
function compactPrices(state, price, arithmetic) {
  const lower = BigInt(state.b), D = BigInt(state.D), xs = state.X.map(BigInt);
  const z = BigInt(price.z), oldH = BigInt(price.H), oldM = BigInt(price.M), oldA = price.a.map(BigInt);
  const K = 6n * xs.reduce((product, f) => product * f, 1n);
  const min = (a,b) => a < b ? a : b, max = (a,b) => a > b ? a : b;
  const ceil = (a,b) => (a+b-1n)/b;
  const P100 = 1n << 100n;
  const eDen = z <= 127n ? 378n : z <= 8191n ? 24570n : z <= 131071n ? 393210n :
    z <= 524287n ? 1572858n : z <= 2147483647n ? 6442450938n :
    z <= 2305843009213693951n ? 6917529027641081850n : 1856910058928070412348686330n;
  function vector(H, M) {
    const floor = ceil(2n*M,H-1n);
    return oldA.map(a => max(floor, ceil(a*M,oldM)));
  }
  function budget(H, M, a) {
    const cap=max(2097153n,min(H,6n*z-1n));
    const sum=a.reduce((sum,x)=>sum+x,0n);
    return ((eDen*M + 8n*cap*M + sum*cap*eDen)*P100 + cap*eDen*M)*K <
      (K-D)*cap*eDen*M*P100;
  }
  if (!budget(oldH, oldM, oldA)) throw Error("old budget invalid");
  let lo = 2n, hi = oldH;
  while (lo < hi) {
    const mid=(lo+hi)/2n;
    if(budget(mid, oldM, vector(mid, oldM))) hi=mid; else lo=mid+1n;
  }
  const H=min(oldH,max(lo+max(2n,lo/16n),z));
  for(let shift=4n;shift<=112n;shift++) {
    const M=1n<<shift, a=vector(H,M);
    if(!budget(H,M,a)) continue;
    const failure=arithmetic.price(lower,D,xs,z,H,M,a);
    if(failure)throw Error("exact compact price: "+failure+" at "+[state.level,lower,D,...xs]);
    return {z:String(z),H:String(H),M:String(M),a:a.map(String)};
  }
  throw Error("could not quantize original price");
}

module.exports={compactPrices};
