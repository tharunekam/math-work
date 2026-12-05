// Run with Node. Pell enumeration uses exact integers. The AGM comparisons are numerical checks.
function requireTrue(test, message) {
  if (!test) throw new Error(message);
}

function seeds() {
  const result = [];
  for (let b = 1; 33 * b * b < 529 * 32; b++) {
    for (let a = 0; a * a <= 33 * b * b; a++) {
      if (a * a - 33 * b * b === -32 && 23 * a < 132 * b)
        result.push([a,b]);
    }
  }
  return result;
}

function agm(a,b) {
  for (let i = 0; i < 25; i++) {
    if (Math.abs(a-b) < 4e-16 * a) break;
    [a,b] = [(a+b)/2,Math.sqrt(a*b)];
  }
  return (a+b)/2;
}

function run() {
  const reduced = seeds();
  requireTrue(JSON.stringify(reduced) === JSON.stringify([[1,1],[10,2],[34,6],[109,19]]),
              "Unexpected reduced representatives");
  let congruent = 0, periodTests = 0, normTests = 0;
  const first = [];
  let largestScaledError = 0;
  for (const [initialA,initialB] of reduced) {
    let a = BigInt(initialA), b = BigInt(initialB);
    for (let n = 0; n < 128; n++) {
      requireTrue(a*a-33n*b*b === -32n,"Pell norm");
      const [nextA,nextB] = [23n*a+132n*b,4n*a+23n*b];
      requireTrue(23n*nextA-132n*nextB === a && 23n*nextB-4n*nextA === b,"unit inverse");
      if (a > 23n && (a-23n)%33n === 0n) {
        const t = (a-23n)/33n, s = b;
        requireTrue(33n*t*t+46n*t+17n === s*s,"positive Pell parameter");
        requireTrue(1024n*(a*a-33n*b*b) === -32768n,"scaled norm numerator");
        congruent++;
        if (n < 6) first.push(t.toString());
        if (t <= 100000000000n) {
          const T = Number(t), B = 12*T+7, C = 12*T*T+19*T+8;
          const complementary = Math.sqrt((C-B)/(B*(C-1)));
          const period = Math.PI/(agm(1,complementary)*Math.sqrt(1-1/C));
          const g = (32/11)*(Number(a)+Math.sqrt(33)*Number(b));
          const scaled = T*Math.abs(period-Math.log(g))/Math.log(2+T);
          requireTrue(scaled < 4,"period numerical check");
          largestScaledError = Math.max(scaled,largestScaledError);
          periodTests++;
        }
      }
      [a,b] = [nextA,nextB];
    }
  }
  for (let x=1n; x<=10000n; x++) {
    const q=BigInt(Math.floor(Math.sqrt(Number(x+1n))));
    if (q*q===x+1n) {
      requireTrue((1n+q)**2n*(q-1n)===x*(q+1n),"rational eta square");
    } else {
      requireTrue(1n-(x+1n)===-x,"relative norm of eta");
    }
    normTests++;
  }
  first.sort((a,b)=>Number(BigInt(a)-BigInt(b)));
  return {reduced_seeds:reduced, steps_per_seed:128, positive_integral_parameters:congruent,
          first_positive_examples:first, norm_identity_examples:normTests,
          numerical_period_comparisons:periodTests, max_scaled_period_error:largestScaledError};
}
console.log(JSON.stringify(run(),null,2));
