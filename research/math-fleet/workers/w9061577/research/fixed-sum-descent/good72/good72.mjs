import assert from 'node:assert/strict';

const a = -9n;
const b = -14460768n;
const point = [2242389n, 3357889740n, 1n]; // (X/D^2,Y/D^3)
function gcd(x, y) {
  x = x < 0n ? -x : x;
  y = y < 0n ? -y : y;
  while (y) [x, y] = [y, x % y];
  return x;
}
function sqrtExact(n) {
  let s = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (s + n / s) / 2n;
    if (next >= s) break;
    s = next;
  }
  assert.equal(s*s, n);
  return s;
}
function normalized(X, Y, D) {
  if (D < 0n) { D = -D; Y = -Y; }
  const g = sqrtExact(gcd(D*D, X));
  assert.equal(Y % (g**3n), 0n);
  return [X/(g*g), Y/(g**3n), D/g];
}
function addFixed(q) {
  const [x,y,d] = q, [x0,y0] = point;
  const d2 = d*d;
  let u, v, sum;
  if (x === x0*d2) {
    if (y !== y0*d**3n) throw Error('unexpected point at infinity');
    u = 3n*x*x+a*d**4n; v=2n*y; sum=2n*x;
  } else {
    u=y-y0*d**3n; v=x-x0*d2; sum=x+x0*d2;
  }
  const X = u*u-sum*v*v;
  return normalized(X, u*(x*v*v-X)-y*v**3n, d*v);
}
function valuation(n,p) {
  assert.notEqual(n,0n);
  let e=0;
  while(n%p===0n) { n/=p; e++; }
  return e;
}
const mod=(x,p)=>(x%p+p)%p;
const disc=-16n*(4n*a**3n+27n*b**2n);
assert.equal(disc,-(2n**6n*3n**6n*11n*37n*40487n*117503n));
function prime(n){if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true;}
for(const p of [2n,3n,11n,37n,40487n,117503n,15973289n])assert(prime(p));
assert(240n**27n > 324n**9n*2242389n**3n*10n);
assert(240n**4n+18n*240n**2n+115686144n*240n+81n < 10n*240n**4n);
assert.equal(point[1]**2n,point[0]**3n+a*point[0]+b);

function finiteGroup(p) {
  let order=1; const doubles=new Set();
  for(let x=0n;x<p;x++)for(let y=0n;y<p;y++){
    if (mod(y*y-x**3n-a*x-b,p)!==0n) continue;
    order++;
    if(y===0n)continue;
    for(let t=0n;t<p;t++){
      if(mod(4n*y*y*(t+2n*x)-(3n*x*x+a)**2n,p)===0n)doubles.add(Number(t));
    }
  }
  return [order,[...doubles].sort((a,b)=>a-b)];
}
assert.notEqual(disc%7n,0n); assert.notEqual(disc%19n,0n);
assert.deepEqual(finiteGroup(7n),[8,[4]]); assert.equal(finiteGroup(19n)[0],15);
assert.equal(mod(point[0],7n),2n);
const q=15973289n,x=mod(point[0],q),y=mod(point[1],q);
assert.notEqual(disc%q,0n); assert.notEqual(y,0n);
// x(2P)=x(P) and P is affine/nonzero, so 2P=-P.
assert.equal(mod((3n*x*x+a)**2n-12n*x*y*y,q),0n);
let Q=point, even=0, odd=0;
for(let k=1;k<=54;k++){
  const [X,Y,D]=Q;
  const vx=valuation(X,3n)-2*valuation(D,3n), vy=valuation(Y,3n)-3*valuation(D,3n);
  if(k===54){assert.equal(vx,-6);assert.equal(vy,-9);}
  if(k%3!==0){
    assert.equal(valuation(D,3n),0);
    if(k%2===0){assert.equal(vx,0);even++;} else {assert.equal(vy,2);odd++;}
  }
  if(k!==54)Q=addFixed(Q);
}
assert.equal(even,18);assert.equal(odd,18);
console.log(JSON.stringify({j:72,disc:String(disc),smallGoodOrders:[8,15],doubleXmod7:[4],
    xPmod7:2,period:54,thirdAdicFormalDepth:3,evenUnitX:even,oddValuationTwoY:odd,
    reductionPrime:Number(q),pointOrder:3,sourcePoints:0,rankUpperBoundRequires:'rank.gp'}));
