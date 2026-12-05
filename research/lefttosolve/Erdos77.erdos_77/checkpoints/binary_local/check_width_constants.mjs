function verify() {
  const windows = [];
  for (let b = 0n; b <= 1024n; ++b) {
    const a = b + 3n;
    const child = 2n ** a;
    const width = (a + 1n) * child;
    const nextWidth = (a + 2n) * 2n * child;
    const exponent = 2n * child + 1n;
    const scale = 16n * width;
    const capLog = 2n * a + 7n;
    const lower = 32n * width + 2n;
    const upper = 80n * width + 2n;
    if (!(32n * nextWidth + 2n <= upper &&
          width + 1n <= a * exponent &&
          upper - 1n <= 2n ** capLog &&
          2n * capLog * (exponent + 1n) < scale &&
          2n * scale + 2n <= lower)) throw Error("Window " + b);
    if (b < 4n) windows.push([b,lower,upper,32n*nextWidth+2n,scale-2n*capLog*(exponent+1n)].map(String));
  }
  let distributions = 0;
  let admissibleTests = 0;
  for (let W=0; W<=12; ++W) {
    for (let n=0; n<=8; ++n) {
      function visit(weights,maximum) {
        if (weights.length<n) {
          for (let z=0; z<=maximum; ++z) {
            if (weights.length && weights[0]+z>W) continue;
            visit([...weights,z],z);
          }
          return;
        }
        ++distributions;
        for (let j=1; j<=10; ++j) {
          const heavy=weights.filter(z=>W<j*z).length;
          for (let e=0; e<=8; ++e) {
            if (2*n>j**e || 2*heavy>2**e) continue;
            ++admissibleTests;
            const total=weights.reduce((sum,z)=>sum+z**(e+1),0);
            if (total>W**(e+1)) throw Error(JSON.stringify({W,n,weights,j,e,total}));
          }
        }
      }
      visit([],W);
    }
  }
  return {quantile_moment_distributions:distributions,admissible_quantile_moment_tests:admissibleTests,
    checked_window_indices:[0,1024],maximum_n:8,maximum_weight:12,maximum_j:10,maximum_e:8,
    arithmetic:"Array tests use exact IEEE integers (all sums <2^53). Scale-window tests use arbitrary precision BigInt.",
    window_examples_b_lower_upper_next_margin:windows};
}

console.log(JSON.stringify(verify(),null,2));
