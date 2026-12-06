import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
function uniformMixedSharp(Q=1100n,I=1500n) {
 const D=1n<<80n,ceil=(a,b)=>(a+b-1n)/b,lg=n=>BigInt(n.toString(2).length-1);
 function cubeCeil(n){let a=0n,b=1n;while(b**3n<n)b*=2n;while(a+1n<b){const m=(a+b)/2n;if(m**3n<n)a=m;else b=m;}return b;}
 const rows=[];let total=0n;
 for(const a of [1n,2n])for(let k=0;k<=64;k++){
  const H=a*Q*3n**BigInt(k),c=864n*a*a,e=k===0?(a===1n?H:H/2n):(a===1n?2n*H/3n:H/3n);
  const wa=k===0?1n:9n,wb=k===0?1n:4n;
  const cr=cubeCeil(c*H*H),floor=cr**3n===c*H*H?cr:cr-1n;
  const geom=ceil(D*wa*(10n+7n*e)*cr,wb*10n*lg(H-1n)*H*H);
  let excess=0n;for(let i=1n;i<=I;i++){const terms=[[24n,i]];if(a===2n)terms.push([48n*H,(2n*i-1n)*H-1n]);
   for(let [u,v] of terms){if(u>2n*v){u=2n;v=1n;}
    const linear=ceil(D*wa*u,wb*v*H),quartic=ceil(D*wa*27n*u**4n,wb*256n*c*v**4n);
     let bound=linear<quartic?linear:quartic;
     if(27n*u**3n*H>=64n*c*v**3n){
       const diff=u*H-v*floor;
       const point=diff>0n?ceil(D*wa*diff,wb*v*H*H):0n;
       if(point<bound)bound=point;
     }
     excess+=bound;
   }}
  const discarded=ceil(D*wa*2n*27n*49n**4n,wb*256n*c*3n*I**3n);
  const charge=geom+excess+discarded;
  rows.push({a:String(a),k,H:String(H),geom:String(geom),excess:String(excess),discarded:String(discarded),charge:String(charge)});total+=charge;
 }
 const remainder=ceil(D*4000n,3n**21n);total+=remainder;
 return {Q:String(Q),I:String(I),denominator:String(D),rows,remainder:String(remainder),numerator:String(total)};
}
function tailPower(q,e){
 const D=1n<<80n;function floor(n){let a=0n,b=1n;while(b**3n<=n)b*=2n;while(a+1n<b){let m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;}
 const s=floor(q*100n**3n),x=floor(q**e*1000n**3n),num=D*36n*1000n*s,den=5n*x*(s-100n);
 if(q**e<2n**24n)throw Error('tail out of range');return (num+den-1n)/den;
}
const read=(p)=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const unit=1n<<80n, base=read('../one-odd-prime-ternary/summary.json'),core=read('../one-odd-prime-ternary/mixed-cores.json')[1];
const rows=read('finite-211.json');
for(const row of rows){const q=BigInt(row.q);let e=2n,charge=0n;const individual=[];for(;q**e<2n**24n;e++){const n=uniformMixedSharp(q**e,500n).numerator;individual.push([Number(e),n]);charge+=BigInt(n);}
  assert.deepEqual(individual,row.individual);const tail=tailPower(q,e);charge+=tail;
  assert.equal(String(tail),row.tail);assert.equal(Number(e),row.tail_from);
  const frac=base.finite[String(q)].fractions.map(x=>({num:String(BigInt(x.num)*unit-BigInt(x.den)*charge),den:String(BigInt(x.den)*unit)}));assert.deepEqual(frac,row.frac);
  if(q>=211n) for(const f of frac)assert(10000n*BigInt(f.num)>158n*BigInt(f.den));
}
assert.deepEqual(rows.map(r=>r.q),Object.keys(base.finite).map(Number).sort((a,b)=>a-b));
const u=[uniformMixedSharp(1100n,400n),uniformMixedSharp(1100n**2n,400n)],tail=tailPower(1100n,3n),reg=30774088320338620953867n;
const result={Q:1100,direct:u.map(s=>s.numerator),geometric_tail:String(tail),regular_tail:String(reg),fraction:core.parities.map(r=>({num:String(BigInt(r.base)*unit-BigInt(r.total)*(reg+tail+u.reduce((s,x)=>s+BigInt(x.numerator),0n))),den:String(BigInt(r.total)*unit)}))};
assert.deepEqual(result,read('uniform-1100.json'));for(const f of result.fraction)assert(10000n*BigInt(f.num)>263n*BigInt(f.den));
console.log('138 finite primes plus all primes q>=1100 verified; every q>=211 and all exponents A,J leave >1.58% on both parities');
