// Node.js 20+. Run without arguments.
import assert from 'node:assert/strict';

function constant(c) {
  return new Map(c === 0 ? [] : [[0,c]]);
}
function variable(index) {
  return new Map([[16**index,1]]);
}
function add(...terms) {
  const out = new Map();
  for (const term of terms) for (const [m,c] of term) {
    const sum = (out.get(m) || 0) + c;
    if (sum) out.set(m,sum); else out.delete(m);
  }
  return out;
}
function multiply(...factors) {
  let result=constant(1);
  for (const factor of factors) {
    const terms=[];
    for (const [m,c] of result) for (const [n,d] of factor)
      terms.push(new Map([[m+n,c*d]]));
    result=add(...terms);
  }
  return result;
}
const neg=p=>multiply(constant(-1),p);
const sub=(a,b)=>add(a,neg(b));
const [r,n,j,K,D]=Array.from({length:5},(_,i)=>variable(i));
const one=constant(1), r2=multiply(r,r), r3=multiply(r2,r);
const S=add(one,r,r2), nS=multiply(n,S);
const left=[
  add(neg(multiply(j,sub(one,r3))),multiply(nS,sub(one,r))),
  add(neg(multiply(j,K)),multiply(nS,K),multiply(D,r)),
  add(neg(multiply(j,K,r2,r2)),multiply(nS,r2,K),neg(multiply(D,r2))),
];
const E=[multiply(sub(one,r3),sub(n,j)),add(multiply(K,sub(nS,j)),multiply(D,r)),
         multiply(r2,sub(multiply(K,sub(nS,multiply(r2,j))),D))];
for(let i=0;i<3;i++) assert.equal(sub(left[i],E[i]).size,0);
const hcoef=sub(E[2],multiply(j,sub(one,r2),K,r2));
assert.equal(sub(hcoef,multiply(r2,sub(multiply(K,sub(nS,j)),D))).size,0);
assert.equal(sub(add(E[1],hcoef),
    add(multiply(add(one,r2),K,sub(nS,j)),multiply(D,r,sub(one,r)))).size,0);

function gcd(x,y) {
  if(x<0n)x=-x;
  while(y){const t=x%y;x=y;y=t;}
  return x<0n?-x:x;
}
function rat(a,b=1n) {
  a=BigInt(a);b=BigInt(b);
  assert(b!==0n);
  if(b<0n){a=-a;b=-b;}
  const g=gcd(a,b);
  return [a/g,b/g];
}
const plus=(...xs)=>xs.reduce(([a,b],[c,d])=>rat(a*d+c*b,b*d),rat(0));
const times=(...xs)=>xs.reduce(([a,b],[c,d])=>rat(a*c,b*d),rat(1));
const minus=(a,b)=>plus(a,[-b[0],b[1]]);
const over=(a,b)=>times(a,[b[1],b[0]]);
let cases=0,rows=0;
for(let degree=1;degree<=20;degree++) for(let den=2;den<=9;den++) {
  for(let num=1;num<den;num++) {
    if(gcd(BigInt(num),BigInt(den))!==1n)continue;
    const r=rat(num,den),r2=times(r,r),r3=times(r2,r),S=plus(rat(1),r,r2);
    const n=rat(degree),D=rat(degree+1);
    const K=over(times(D,D),times(n,n,minus(rat(1),r)));
    const k=times(rat(-1),K),l=times(r2,K),alpha=times(rat(-1),n,K,S);
    let [f,g,h]=[rat(0),rat(1),r];
    for(let i=degree-1;i>=0;i--) {
      const j=rat(i),j1=rat(i+1),b=over(j1,D);
      const E=plus(times(minus(rat(1),r3),minus(n,j),f),
                   times(plus(times(K,minus(times(n,S),j)),times(D,r)),g),
                   times(r2,minus(times(K,minus(times(n,S),times(r2,j))),D),h));
      assert(E[0]>0n);
      if(!i){
        const G=times(b,plus(f,times(K,g))),H=times(b,minus(times(r,f),times(l,h)));
        const residual=minus(plus(times(k,times(rat(-1),r,g)),times(l,times(rat(-1),h))),
                             times(alpha,minus(G,H)));
        assert.deepEqual(residual,times(b,K,E));
        break;
      }
      const F=over(times(D,b,E),times(minus(rat(1),r2),j,minus(D,j)));
      const G=plus(times(b,plus(f,times(K,g))),over(times(minus(D,j),F),D));
      const H=plus(times(b,minus(times(r,f),times(l,h))),over(times(minus(D,j),F),D));
      assert(F[0]>0n && H[0]>0n && minus(G,H)[0]>0n);
      assert.deepEqual(plus(times(j,F),times(rat(-1),j1,f),times(k,j1,g)),times(D,minus(F,G)));
      assert.deepEqual(plus(times(j,F),times(rat(-1),r,j1,f),times(l,j1,h)),times(D,minus(F,H)));
      assert.deepEqual(plus(times(k,minus(times(j,G),times(r,j1,g))),
                            times(l,minus(times(j,H),times(j1,h)))),times(alpha,minus(G,H)));
      [f,g,h]=[F,G,H];rows++;
    }
    cases++;
  }
}
console.log(JSON.stringify({symbolicIdentities:5,rationalInstances:cases,descendingRows:rows}));
