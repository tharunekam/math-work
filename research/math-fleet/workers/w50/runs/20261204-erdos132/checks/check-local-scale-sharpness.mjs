import assert from "node:assert/strict";

const sites = Array.from({length: 6}, (_, j) => [j, j*j]);
const all = [0,1,2,3,4,5];
const square = ([a,b],[c,d]) => (a-c)**2+(b-d)**2;
const marked = (i,j) => i===0 && j===5;
const cross = ([a,b],[c,d],[x,y]) => (c-a)*(y-b)-(d-b)*(x-a);
const pairs = s => s.flatMap((i,k) => s.slice(k+1).map(j => [i,j]));
const choose = mask => all.filter(j => mask>>j & 1);
const gcd = (a,b) => b===0 ? Math.abs(a) : gcd(b,a%b);
const frac = (a,b) => [a/gcd(a,b),b/gcd(a,b)];

const level = square(sites[0],sites[5]);
assert.equal(level,650);
assert.equal(pairs(all).filter(([i,j]) => square(sites[i],sites[j])===level).length,1);
assert.ok(pairs(all).every(([i,j]) => square(sites[i],sites[j])<=level));
let total=0;
const countBySize=Array(5).fill(0);
const reflectionScales = {};
for (let mask=0; mask<64; mask++) {
  const S=choose(mask);
  if (S.length>4) continue;
  total++;
  countBySize[S.length]++;
  let den=1, num=2, W=1;
  let image=sites;
  if (S.includes(0)&&S.includes(5)) {
    const extra=S.filter(i=>i!==0&&i!==5);
    for (const i of [1,2,3,4]) if (extra.length<2&&!extra.includes(i)) extra.push(i);
    extra.sort((a,b)=>a-b);
    const [i,j]=extra, A=sites[i], B=sites[j];
    W=square(A,B);
    const dp=cross(A,B,sites[0]), dq=cross(A,B,sites[5]);
    assert.notEqual(dp*dq,0);
    assert.notEqual(square(A,sites[0]),square(A,sites[5]));
    const [dx,dy]=[B[0]-A[0], B[1]-A[1]];
    image=sites.map(([x,y])=>[W*x,W*y]);
    image[0]=[2*dy*dp,-2*dx*dp];
    [num,den]=frac(650*W+4*dp*dq,650*W);
    assert.ok(num>0 && num!==den);
    reflectionScales[extra.join(",")]=[num,den];
  }
  for (const [i,j] of pairs(S)) {
    const before=square(sites[i],sites[j]), after=square(image[i],image[j]);
    assert.ok(after>0);
    if (marked(i,j)) assert.equal(after*den,before*W*W*num);
    else assert.equal(after,before*W*W);
    assert.ok(Number.isSafeInteger(after*den));
    assert.ok(Number.isSafeInteger(before*W*W*num));
  }
}
assert.equal(total,57);
const rigidFive=[];
for (const k of [1,2,3,4]) {
  const anchors=[1,2,3,4].filter(j=>j!==k);
  assert.notEqual(cross(...anchors.map(j=>sites[j])),0);
  rigidFive.push([0,...anchors,5]);
}
for (const [i,j] of pairs(all)) for (const k of all.filter(k=>k>j)) assert.notEqual(cross(sites[i],sites[j],sites[k]),0);
console.log(JSON.stringify({sites,singleMarkedSquaredLength:level,properSubsetsOfSizeAtMostFour:total,countBySize,independentExactReflectionScaleByAnchorPair:reflectionScales,rigidFiveSiteRestrictionsWithThreeNoncollinearFrozenAnchors:rigidFive,fullSetRigidByTrilateration:true},null,2));
