"use strict";

function requireTest(ok, label) {
  if (!ok) throw new Error(label);
}

function verifyOrdinaryRow(sites) {
  const sums = new Set();
  for (let k = 0; k < sites.length; k++)
    for (let j = 0; j <= k; j++)
      for (let i = 0; i <= j; i++) {
        const sum = sites[i] + sites[j] + sites[k];
        requireTest(!sums.has(sum), "repeated unordered triple sum");
        sums.add(sum);
      }
  return sums.size;
}

function distances(sites) {
  const gaps = new Set();
  for (let j = 0; j < sites.length; j++)
    for (let i = 0; i < j; i++)
      gaps.add(sites[j] > sites[i] ? sites[j] - sites[i] : sites[i] - sites[j]);
  return gaps;
}

function witness(m, edges) {
  const x = Array.from({length: m}, (_, i) => 128n ** BigInt(i));
  const sites = x.slice();
  for (let e = 0; e < edges.length; e++) {
    const [i, j] = edges[e], d = x[j] - x[i];
    const marker = 128n ** BigInt(m + e);
    sites.push(marker, marker + 5n*d, marker + 12n*d);
  }
  const tripleCount = verifyOrdinaryRow(sites);
  const gaps = distances(sites);
  const expected = new Set(edges.map(([i,j]) => i*m+j));
  for (const scale of [5n,7n,12n])
    for (let j = 0; j < m; j++)
      for (let i = 0; i < j; i++)
        requireTest(gaps.has(scale*(x[j]-x[i])) === expected.has(i*m+j),
                    "incorrect native graph");
  return {m, sites: sites.length, eachEdges: edges.length, triples: tripleCount};
}

function triangleFreeTemplates(m) {
  const pairs = [];
  for (let j=1; j<m; j++) for(let i=0; i<j; i++) pairs.push([i,j]);
  let count = 0, triples = 0;
  for (let mask=0; mask<2**pairs.length; mask++) {
    const edges = pairs.filter((_,i) => (mask & (1<<i)) !== 0);
    const present = new Set(edges.map(([i,j]) => i*m+j));
    let triangle = false;
    for (let k=2; k<m; k++) for (let j=1; j<k; j++) for(let i=0; i<j; i++)
      if (present.has(i*m+j) && present.has(j*m+k) && present.has(i*m+k))
        triangle=true;
    if (triangle) continue;
    const receipt = witness(m, edges);
    triples += receipt.triples;
    count++;
  }
  return {m, count, checkedTriples: triples};
}

function arithmetic() {
  // For the bootstrap a >= c*m, use (16R+1)/(3a) <= [16(1-c)+1/m]/(3c).
  for (let m=768n; m<=4096n; m++) {
    requireTest(13n*(16n*m+1n) <= 210n*m, "coarse largest-line bound");
    requireTest(40n*(2n*m-210n) >= 69n*m, "23/40 bootstrap");
    requireTest(16n*17n*m+40n <= 12n*23n*m, "minus four");
    requireTest(50n*(2n*m-12n) >= 99n*m, "33/50 bootstrap");
    requireTest(16n*17n*m+50n <= 9n*33n*m, "minus three");
    requireTest(12n*(26n*m)+3n < m*m, "two-line contradiction");
    requireTest(m*m-732n*m-1161n>0n, "final single-line contradiction");
  }
  // Uniform stability at m >= 10000. All quantities below are multiples of 1/30000.
  const den=30000n, E=63n, limT=3n, one=3n;
  const main=2n*den/3n+2n*one+2n*E;
  const fullUpper2=main*main+2n*den*(3n*E+6n*one);
  requireTest(fullUpper2*1000n < 468n*den*den, "234/1000 estimate");
  requireTest(4n*(den/6n+20n*one+2n*E+limT+one) < den, "second layer check");
  return {smallestM:768,largestExplicitM:4096,stabilityStartingM:10000};
}

function main() {
  const balanced=[];
  for(let m=2;m<=9;m++){
    const edges=[];
    for(let i=0;i<Math.floor(m/2);i++) for(let j=Math.floor(m/2);j<m;j++) edges.push([i,j]);
    balanced.push(witness(m,edges));
  }
  return {arithmetic:arithmetic(),templateCensus:triangleFreeTemplates(5),balanced};
}
const result=main();
if(typeof console !== "undefined") console.log(JSON.stringify(result,null,2));
