// Two exact modular algorithms for the first power on the projective line after 33.
'use strict';
const p = 10716061, norm = 1606226;
const expected = 24368045;
const base = [0,1,4,14,33];
function scalarRecurrence() {
  const hits=[];
  let a=1,b=0,c=0;
  for (let j=0; j<=expected; j++) {
    if (c===0) hits.push(j);
    let nextB=a-c, nextC=b+c;
    if (nextB<0) nextB+=p;
    if (nextC>=p) nextC-=p;
    [a,b,c]=[(norm*c)%p,nextB,nextC];
  }
  return hits;
}
const prime = BigInt(p), constant = BigInt(norm);
function mod(x) { return (x%prime+prime)%prime; }
function fieldMul(a,b) {
  const g=Array(5).fill(0n);
  for (let i=0;i<3;i++) for (let j=0;j<3;j++) g[i+j]+=a[i]*b[j];
  for (let i=4;i>=3;i--) {
    g[i-3]+=constant*g[i]; g[i-2]-=g[i]; g[i-1]+=g[i];
  }
  return g.slice(0,3).map(mod);
}
function fieldPower(n) {
  let b=[0n,1n,0n], out=[1n,0n,0n];
  while(n) {
    if (n%2) out=fieldMul(out,b);
    b=fieldMul(b,b); n=Math.floor(n/2);
  }
  return out;
}
function babyGiant() {
  const width=4937;
  const baby=Array.from({length:width},(_,i)=>fieldPower(i).map(Number));
  const stride=fieldPower(width);
  let giant=[1n,0n,0n];
  const hits=[];
  for (let start=0;start<=expected;start+=width) {
    const [a,b,c]=giant.map(Number);
    const line=[c,(b+c)%p,(a+b)%p];
    for (let k=0;k<width && start+k<=expected;k++) {
      const v=baby[k];
      if ((line[0]*v[0]+line[1]*v[1]+line[2]*v[2])%p===0) hits.push(start+k);
    }
    giant=fieldMul(giant,stride);
  }
  return hits;
}
function ordinaryExtension() {
  for(let x=34;x<=54;x++) {
    const row=[...base,x],sums=new Set();
    for(let i=0;i<6;i++) for(let j=i;j<6;j++) for(let k=j;k<6;k++)
      sums.add(row[i]+row[j]+row[k]);
    if(sums.size===56)return x;
  }
  throw Error('ordinary extension missing');
}
function verify() {
  if(3*(p-1)**2>=Number.MAX_SAFE_INTEGER||norm*(p-1)>=Number.MAX_SAFE_INTEGER)
    throw Error('unsafe scalar arithmetic');
  const r=scalarRecurrence(),g=babyGiant();
  if(String(r)!==String([...base,expected])||String(g)!==String(r))throw Error('cross-check failed');
  return {checked_inclusive:[0,expected],scalar_hits:r,baby_giant_hits:g,giant_width:4937,
    first_ordinary_extension:ordinaryExtension(),smallest_rank_six_price:[expected,216]};
}
console.log(JSON.stringify(verify()));
