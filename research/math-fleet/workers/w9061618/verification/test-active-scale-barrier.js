// Check the volume test entirely in integer arithmetic at the worst allowed
// crossing: u = r / ((1-r)*L), d = r / L.
const P = 5000, scaleDen = 100;
let accepted = 0, empty = 0, counted = 0, trials = 0;
let bestN = 0, bestD = 1, bestP = 0, bestM = 0;
for (let p = 1; p <= P/2; p++) {
  for (let m = scaleDen; m <= 4*scaleDen; m++) {
    trials++;
    const un = p*scaleDen, ud = (P-p)*m, dn = p*scaleDen, dd = P*m;
    const vanishes = un*P <= (P-p)*ud;
    const fits = 2*p*(ud+un) <= (P+p)*ud;
    if (!vanishes && !fits) continue;
    if (![dn*dn, 2*dn*dd, dd*dd].every(Number.isSafeInteger)) throw new Error("unsafe integer");
    if (dn*dn+2*dn*dd > dd*dd) throw new Error("barrier violated");
    // The squared spacing bound uses r=L*d at this crossing.
    if (2*p*p*scaleDen > m*(P-p)*(P-p)) throw new Error("spacing tradeoff");
    if (dn*bestD > bestN*dd) {bestN=dn; bestD=dd; bestP=p; bestM=m;}
    accepted++;
    if (vanishes) empty++;
    if (fits) counted++;
  }
}
console.log(JSON.stringify({trials,accepted,empty,counted,bestRational:[bestN,bestD],bestRate:[bestP,P],bestVolumeSpacing:[bestM,scaleDen]}));
