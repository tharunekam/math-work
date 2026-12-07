// Exact signed Gram coefficients for the five-site family over Q(r).
// The chosen P,Q satisfy 2<P,Q>=1-r, ||P||²=1 and ||Q||²=r.
const sites = [[0,0],[-1,0],[1,0],[0,1],[0,-1]];
const expected = new Map([["1,0",2],["2,0",2],["4,0",1],["0,1",2],["0,2",2],["0,4",1]]);
const counts = new Map();
const rows = [];
for (let j=0;j<sites.length;j++) {
  for (let i=0;i<j;i++) {
    const a = sites[i][0]-sites[j][0];
    const b = sites[i][1]-sites[j][1];
    const constant = a*a+a*b;
    const linear = b*b-a*b;
    const key = [constant,linear].join(",");
    counts.set(key,(counts.get(key) ?? 0)+1);
    rows.push({i,j,constant,linear});
  }
}
if (counts.size !== expected.size || [...expected].some(([k,n]) => counts.get(k) !== n))
  throw new Error("The independent Gram profile differs from the asserted six-length pattern");
const receipt = {pairs:rows, multiplicities:Object.fromEntries(expected)};
console.log(JSON.stringify(receipt,null,2));
