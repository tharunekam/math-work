"use strict";

function verifyEndpointTripleBound() {
  const H=10n**9n, Q=10n**6n;
  function coefficients(numerator) {
    const t=6n*numerator;
    return [324n*t*t*Q**3n, -324n*(t+H)*H*Q**2n,
            (36n*t+198n*H)*H*Q, -23n*H*H];
  }
  function value(c,x) { return ((c[3]*x+c[2])*x+c[1])*x+c[0]; }
  function derivative(c,x) { return (3n*c[3]*x+2n*c[2])*x+c[1]; }
  const upper=coefficients(280123409n);
  const intervals=[];
  function certify(a,b) {
    const length=b-a;
    const first=3n*value(upper,a), last=3n*value(upper,b);
    const values=[first,first+length*derivative(upper,a),
                       last-length*derivative(upper,b),last];
    if(values.every(x=>x>0n)) {
      intervals.push({start:String(a), end:String(b), minimum_scaled_coefficient:
        String(values.reduce((x,y)=>x<y?x:y))});
      return;
    }
    if(length<=1n) throw Error("Bernstein resolution insufficient");
    const mid=(a+b)/2n;
    certify(a,mid);
    certify(mid,b);
  }
  certify(0n,4n*Q);
  const testValue=value(coefficients(280123408n),2543046n);
  if(testValue>=0n) throw Error("lower comparison failed");
  return {lower:"280123408/1000000000", upper:"280123409/1000000000",
    interval_endpoint_denominator:String(Q), lower_test_point:"2543046/1000000",
    lower_test_scaled_value:String(testValue), bernstein_intervals:intervals};
}
if(typeof require!=="undefined" && require.main===module) {
  console.log(JSON.stringify(verifyEndpointTripleBound(),null,2));
}
