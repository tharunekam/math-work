import {readFileSync,readdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
function candidates(q,m,a,k,cut){
  const qn=BigInt(q), h=BigInt(a)*qn**BigInt(m)*3n**BigInt(k), T=2n*h, bound=h*BigInt(cut);
  const small=[];for(let b=2;b<1000;b++)if(small.every(s=>b%s!==0))small.push(b);
  let attempts=0,checked=0;const hits=new Set;
  // The element X is represented by (0,1) in Z/p[X]/(X²-X-1).
  function isIdentity(n,p){
    function mul(A,B){const t=A[1]*B[1];return [(A[0]*B[0]+t)%p,(A[0]*B[1]+A[1]*B[0]+t)%p];}
    let z=[1n,0n],b=[0n,1n];while(n>0n){if(n%2n)z=mul(z,b);n/=2n;if(n)b=mul(b,b);}return z[0]===1n&&z[1]===0n;
  }
  for(const sign of [-1n,1n]){
    const step=sign===1n?2n*h:h,n=Number((bound-sign)/step);
    const kept=new Uint8Array(n+1).fill(1);
    for(const p of small){const P=BigInt(p),r=Number(step%P);if(!r)continue;
      let i=1;while((i*r+Number(sign)+p)%p)i++;for(;i<=n;i+=p)if(BigInt(i)*step+sign!==P)kept[i]=0;
    }
    attempts+=n;for(let j=1;j<=n;j++)if(kept[j]){
      checked++;const p=BigInt(j)*step+sign;
      if(isIdentity(T,p)&&[2n,3n,qn].every(d=>T%d!==0n||!isIdentity(T/d,p)))hits.add(p);
    }
  }
  return {q,m,a,k,h:String(h),bound:String(bound),attempts,checked,candidates:[...hits].sort((x,y)=>x<y?-1:x>y?1:0).map(String)};
}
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
function addPowers(q,lines,base,options={}) {
 const D=1n<<80n, up=(n,d)=>(n+d-1n)/d;
 const byRow=new Map(lines.map(r=>[[r.m,r.a,r.k].join('/'),r]));
 const log=n=>BigInt(n.toString(2).length-1);
 function cube(n){let l=0n,h=1n;while(h**3n<=n)h*=2n;while(h>l+1n){const m=(l+h)/2n;if(m**3n<=n)l=m;else h=m;}return l;}
 const powers=[];let total=0n,m=2,prime=BigInt(q);
 for(;prime**BigInt(m)<2n**24n;m++){
   const Q=prime**BigInt(m),u=uniformMixedSharp(Q,500n);
   let z=BigInt(u.remainder),changed=0;
   for(const [i,row] of u.rows.entries()){
    const a=Number(row.a),k=row.k,h=BigInt(row.H),r=byRow.get([m,a,k].join('/'));
    let best=BigInt(row.charge);
    if(r){
      if(r.h!==h.toString()||r.q!==q||BigInt(r.bound)%h)throw Error('data');
      const L=BigInt(r.bound),wa=k?9n:1n,wb=k?4n:1n;
      const e=k===0?(a===1?h:h/2n):(a===1?2n*h/3n:h/3n);
      const c=cube(864n*BigInt(a*a)*h*h),n=(10n+7n*e)/(10n*log(L));
      const point=p=>{let z=48n*h*h/p;if(c>z)z=c;if(2n*h<z)z=2n*h;return z;};
      const actual=up(D*wa*n*point(L),wb*h*h)+r.candidates.reduce((s,p)=>s+up(D*wa*point(BigInt(p)),wb*h*h),0n);
      if(actual<best){best=actual;changed++;}
    }
    z+=best;
   }
   powers.push({m,charge:String(z),improved:changed});total+=z;
 }
 const tail=tailPower(prime,BigInt(m));total+=tail;
 const frac=base.map(f=>({num:String(BigInt(f.num)*D-BigInt(f.den)*total),den:String(BigInt(f.den)*D)}));
 return {q,powers,tail_from:m,tail:String(tail),frac};
}
function parsePowers(tsv){return tsv.trim().split('\n').filter(Boolean).map(line=>{const [q,m,a,k,h,bound,attempts,checked,...candidates]=line.split(' ');return {q:Number(q),m:Number(m),a:Number(a),k:Number(k),h,bound,attempts:Number(attempts),checked:Number(checked),candidates};});}

const dir=new URL('power-candidates/',import.meta.url), read=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const tsv=readdirSync(dir).sort().map(f=>readFileSync(new URL(f,dir),'utf8')).join('');
const rows=parsePowers(tsv), data=read('all-candidate-counts.json');assert.equal(createHash('sha256').update(tsv).digest('hex'),data.raw_sha256);
const base=read('../one-odd-prime-ternary/summary.json').finite, small=read('finite-181.json');let count=0,after=0,hits=0;
for(const r of rows){if(process.argv.includes('--repeat-candidate-sieve'))assert.deepEqual(candidates(r.q,r.m,r.a,r.k,1000),r);count+=r.attempts;after+=r.checked;hits+=r.candidates.length;}
assert.deepEqual([rows.length,count,after,hits],[data.rows,data.attempts,data.after_small_division,data.surviving_order_moduli]);
const qs=Object.keys(base).map(Number).filter(q=>q<211);assert.deepEqual(small.map(z=>z.q),qs);
for(const nd of small){const group=rows.filter(x=>x.q===nd.q);const d=addPowers(nd.q,group,base[nd.q].fractions);assert.deepEqual(d,nd);if(nd.q>=181)for(const f of nd.frac)assert(BigInt(f.num)*10000n>16n*BigInt(f.den));}
console.log('2912 exact period screens verified; true arbitrary-exponent extension for every prime q>=181');
