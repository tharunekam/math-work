import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const old = read('./even-fibonacci-million-digits.json');
const receipt = read('./even-fibonacci-thue-bound.json');
const c = 7572528955128868381n, b=260n, p=1447n;
assert.deepEqual(old.abc.map(BigInt),[1n,b,c]);
assert.deepEqual(old.classes.flatMap((r,i)=>r.method==='bounded'?[i]:[]),[6,7,9]);
function powerMod(a,n,m){
  let v=1n;
  for(;n;n>>=1n,a=a*a%m)if(n&1n)v=v*a%m;
  return v;
}
for(let i=2n;i*i<=p;i++)assert.notEqual(p%i,0n);
assert.equal((c-1n)%p,0n);
assert.equal((c-1n)/p%p,74n);
for(const i of [6,7]){
  const [u,,w]=old.classes[i].ds.map(BigInt);
  assert.equal(powerMod(u*w%p,(p-1n)/2n,p),p-1n);
}
const a1=(c-1n)/36n, a2=c-b;
assert.deepEqual(old.classes[9].ds.map(BigInt),[a1,a2,a1*a2]);

function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
function parameterPairs(c){
 let cases=[];
 for(let ell=1;ell<=518;ell++)if(518%ell===0){
   for(let g=1;g<=6;g++)if(6%g===0)cases.push({ell,g,k:6*ell/g});
 }
 const stages=[{modulus:1,remaining:cases.length}];
 for(const M of [64,81]){
   const A=Number(c%BigInt(M)),B=Number((c-260n)%BigInt(M));
   const allowed=new Map;
   for(let s=0;s<M;s++)for(let t=0;t<M;t++){
     if(gcd(gcd(s,t),M)!==1) continue;
     const u=s*s-259*t*t,w=2*s*t,z=s*s+259*t*t;
     const ellPart=gcd(gcd(gcd(u,w),z),M);
     const f=((A*((u%M)**2%M)-B*((w%M)**2%M))%M+M)%M;
     if(!allowed.has(ellPart))allowed.set(ellPart,new Set);
     allowed.get(ellPart).add(f);
   }
   cases=cases.filter(({ell,k})=>allowed.get(gcd(ell,M))?.has(k*k%M));
   stages.push({modulus:M,remaining:cases.length});
 }
 return {stages,cases};
}

function bitlen(n){
  if(n===0n)return 0;
  const s=(n<0n?-n:n).toString(16),h=parseInt(s[0],16);
  return (s.length-1)*4+32-Math.clz32(h);
}
function cfReduce(x,y,target){
  let A=1n,B=0n,C=0n,D=1n,count=0,max=0n;
  if(!(x>=y&&y>0n))throw Error('Invalid continued fraction input');
  while(y>0n&&bitlen(y)>target){
    const n=bitlen(x), saving=Math.min(n-target-4,Math.floor(n/4));
    if(saving>110){
      const lead=2*saving+42,shift=BigInt(n-lead);
      const highX=x>>shift,highY=y>>shift;
      if(highY>0n){
        const b=cfReduce(highX,highY,lead-saving);
        if(b.count){
          const xx=b.A*x+b.B*y,yy=b.C*x+b.D*y;
          if(xx>yy&&yy>0n){
            [A,B,C,D]=[b.A*A+b.B*C,b.A*B+b.B*D,b.C*A+b.D*C,b.C*B+b.D*D];
            x=xx;y=yy;count+=b.count;if(b.max>max)max=b.max;continue;
          }
        }
      }
    }
    const a=x/y;
    [x,y]=[y,x-a*y];[A,B,C,D]=[C,D,A-a*C,B-a*D];
    count++;if(a>max)max=a;
  }
  return {A,B,C,D,x,y,count,max};
}
function floorRoot(n){
 if(n<2n)return n;
 const b=bitlen(n);
 // Seed from a truncated even shift and refine at full precision.
 if(b>400){const sh=Math.floor(b/4)*2, r=floorRoot(n>>BigInt(sh));
   let z=(r+1n)<<BigInt(sh/2);
   for(;;){const y=(z+n/z)>>1n;if(y>=z)return z;z=y;}
 }
 let z=1n<<BigInt(Math.ceil(b/2));
 for(;;){const y=(z+n/z)>>1n;if(y>=z)return z;z=y;}
}
function makeEndpoints(c,n){
 const scale=1n<<BigInt(n),rad1=c*(c-260n),rad2=c*260n*(c-1n);
 const R=floorRoot(rad1<<BigInt(2*n)),L=floorRoot(rad2<<BigInt(2*n));
 if(R*R>(rad1<<BigInt(2*n))||(R+1n)**2n<=(rad1<<BigInt(2*n))||L*L>(rad2<<BigInt(2*n))||(L+1n)**2n<=(rad2<<BigInt(2*n)))throw Error('Square-root interval');
 return {R,L,scale};
}
function cfBound(c,d,sgn,n,boundBits,z){
 const {R,L,scale}=z,den=c*BigInt(d)*scale,mid=L+BigInt(sgn)*R;
 const lower=sgn>0?mid:mid-1n, upper=sgn>0?mid+2n:mid+1n;
 const t=cfReduce(mid,den,bitlen(den)-boundBits-10);
 const {A,B,C,D}=t,qd=C<0n?-C:C;
 if(qd<=(1n<<BigInt(boundBits)))throw Error('Incomplete denominators '+bitlen(qd));
 if([lower,upper].some(k=>!(A*k+B*den>C*k+D*den&&C*k+D*den>0n)))throw Error('End interval outside continued-fraction prefix');
 if(A*D-B*C!==1n&&A*D-B*C!==-1n)throw Error('Non-unimodular reduction');
 if(t.max+2n>=c)throw Error('Large quotient requires exact testing');
 return {coefficient:d,sign:sgn,quotients:t.count,maximum:String(t.max),denominatorBits:bitlen(qd)};
}

assert.deepEqual(parameterPairs(c),receipt.parameterPairs);
const expected=receipt.bound;
const h=expected.decimalExponent;
assert(Number.isSafeInteger(h) && h>0);
const bits=Math.ceil(5*h/6), precision=2*bits+320;
assert.equal(bits,expected.denominatorThresholdBits);
assert.equal(precision,expected.precisionBits);
const endpoints=makeEndpoints(c,precision);
const roots=[];
for(const d of [1,7])for(const sign of [-1,1]){
  roots.push(cfBound(c,d,sign,precision,bits,endpoints));
}
assert.deepEqual(roots,expected.roots);
for(const [x,y]of old.points){
  const X=BigInt(x);
  assert.equal(BigInt(y)**2n,(1n+X)*(1n+b*X)*(1n+c*X));
}
console.log('Verified nine complete classes, the remaining two Thue equations, and the input bound 10^'+h+'.');
