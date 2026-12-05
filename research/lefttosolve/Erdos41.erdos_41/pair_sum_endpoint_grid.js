"use strict";

function verifyPairEndpoint() {
  // sqrt(4+3*1251/1250)-2 lies in these consecutive rational endpoints.
  const scale=10n**9n, y0=646204829n, y1=y0+1n, an=1251n, ad=1250n;
  if((y0+2n*scale)**2n*ad>=(4n*ad+3n*an)*scale**2n ||
     (y1+2n*scale)**2n*ad<=(4n*ad+3n*an)*scale**2n) throw Error("critical point");
  // C³=(1+y)^3/[4(a+y²)^2]. Round numerator up and denominator down.
  const top=(scale+y1)**3n*ad**2n*scale;
  const bottom=4n*(an*scale**2n+ad*y0**2n)**2n;
  if(top*10n**18n>=821490n**3n*bottom) throw Error("pair endpoint");
  // The 1/50 residual for k=2 follows from 1/sqrt(50)<142/1000,
  // sqrt(2/3)/50<17/1000, whose sum 159/1000<7/44<1/(2pi).
  if(50*142**2<=1000**2 || 3*(50*17)**2<=2*1000**2 || 159*44>=7000)
    throw Error("square residual");
  // For k=3, (3/2)*(sqrt(3/2)/50)^(2/3) <127/1000.
  if(81n*1000n**3n>=16n*2500n*127n**3n || 157*44>=7000) throw Error("cube residual");
  return {optimal_y_interval:[String(y0),String(y1)], y_denominator:String(scale),
    upper_cubed_numerator:String(top), upper_cubed_denominator:String(bottom),
    bound:"821490/1000000", k2_L2_grid_residual:"1/(50*m^2)",
    k3_L2_grid_residual:"1/(50*m^(3/2))"};
}
if(typeof require!=="undefined" && require.main===module) {
  console.log(JSON.stringify(verifyPairEndpoint(),null,2));
}
