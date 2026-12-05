"use strict";
function verifyWeakEndpoints() {
  const N=2n**90n, c=280123409n, scale=10n**9n, B=1603n;
  if(4n*2n**30n<=B || 64n*N-16n*B*2n**60n<=18n*N+6n) throw Error("vertex envelope");
  if(B>=9n*14n**2n || B>=3n*24n**2n) throw Error("smoothing roots");
  const d=32768n;
  const vertexNumerator=6n*scale*((d+14n*4n)**2n*N+d*d);
  const vertexDenominator=574636066n*d*d*N;
  if(2n*vertexNumerator>=21n*vertexDenominator) throw Error("finite vertex bound");
  // v=n/N^(1/3)≤4 gives n²/(2N)≤8/2^30 and n/(3N)≤4/(3·2^60).
  const base=(d+24n*4n)**2n*N+3n*d*d, den=scale*d*d*N;
  const triNumerator=3n*c*base*3n*2n**60n + 8n*den*3n*2n**30n + 4n*den;
  const triDenominator=den*3n*2n**60n;
  if(1000n*triNumerator>=846n*triDenominator) throw Error("finite triple bound");
  return {kappa:6, ordered_signed_exception_B:1603, from:"2^90", vertex_numerator:String(vertexNumerator),
    vertex_denominator:String(vertexDenominator), triple_numerator:String(triNumerator),
    triple_denominator:String(triDenominator), vertex_bound:"21/2", triple_bound:"846/1000"};
}
if(typeof require!=="undefined" && require.main===module)console.log(JSON.stringify(verifyWeakEndpoints(),null,2));
