import { readFileSync } from 'node:fs';
import { verifyCovariants } from '../fixed-sum-descent/covariants.mjs';
const data=JSON.parse(readFileSync(new URL('./rhs-data.json',import.meta.url),'utf8'));
function bounds(F,G) {
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function det(mat){const m=mat.map(r=>r.slice()),n=m.length;let prev=1n,sg=1n;
  for(let j=0;j<n-1;j++){let k=j;while(k<n&&!m[k][j])k++;if(k===n)return 0n;
   if(k!==j){[m[j],m[k]]=[m[k],m[j]];sg=-sg;}const pivot=m[j][j];
   for(let i=j+1;i<n;i++)for(let t=j+1;t<n;t++){const x=m[i][t]*pivot-m[i][j]*m[j][t];if(x%prev)throw Error('nonexact Bezout elimination');m[i][t]=x/prev;}prev=pivot;
  }return sg*m[n-1][n-1];}
 function one(f,g){const m=Array.from({length:8},(_,i)=>Array.from({length:8},(_,k)=>{const d=i-k%4;return d>=0&&d<5?(k<4?f:g)[d]:0n;}));
 const D=det(m),coef=Array.from({length:8},(_,k)=>det(m.map((row,i)=>row.map((v,j)=>j===k?(i===0?1n:0n):v))));
 let h=coef.reduce(gcd,D);if(D===0n)throw Error('singular Bezout');const b=D/h,c=coef.map(v=>v/h);
 if(m.some((r,i)=>r.reduce((s,x,k)=>s+x*c[k],0n)!==(i?0n:b)))throw Error('invalid Bezout identity');
 return b<0n?-b:b;}
 const a=one(F,G),b=one([...F].reverse(),[...G].reverse());return a*b/gcd(a,b);
}
// For a primitive pair one coordinate is a p-adic unit. In either chart
// F(x,1) or F(1,x) must equal h times the fourth power of a unit.
function quarticOnly(form, rhs, prime, maxDepth = 20) {
  const p = BigInt(prime), h = BigInt(rhs);
  function valuation(value) {
    if (value === 0n) return Infinity;
    let exponent = 0;
    while (value % p === 0n) { value /= p; exponent++; }
    return exponent;
  }
  const power = exponent => p ** BigInt(exponent);
  const residue = (value, modulus) => (value % modulus + modulus) % modulus;
  const targetExponent = valuation(h);
  const unitPrecision = prime === 2 ? 4 : 1;
  const unitModulus = power(unitPrecision);
  const targetUnit = h / power(targetExponent);
  const unitClasses = new Set();
  for (let t = 1n; t < unitModulus; t++) {
    if (t % p) unitClasses.add(residue(targetUnit * t**4n, unitModulus));
  }
  let visits = 0, pending = false;
  function visit(center, depth, [a,b,c,d,e]) {
    visits++;
    const x = center;
    const value = ((((a*x+b)*x+c)*x+d)*x+e);
    const exponent = valuation(value);
    // Taylor expansion at x: the nonconstant terms on x+p^depth Z_p
    // have valuations at least these four numbers.
    const precision = Math.min(
      valuation(((4n*a*x+3n*b)*x+2n*c)*x+d) + depth,
      valuation((6n*a*x+3n*b)*x+c) + 2*depth,
      valuation(4n*a*x+b) + 3*depth,
      valuation(a) + 4*depth
    );
    if (Math.min(exponent,precision) !== Math.min(targetExponent,precision)) return false;
    if (precision > targetExponent) {
      const m = power(Math.min(unitPrecision, precision-targetExponent));
      const unit = residue(value / power(targetExponent), m);
      if (![...unitClasses].some(t => t % m === unit)) return false;
    }
    if (exponent === targetExponent &&
        unitClasses.has(residue(value / power(targetExponent),unitModulus))) return true;
    if (depth === maxDepth) { pending = true; return false; }
    const step = power(depth);
    for (let digit = 0n; digit < p; digit++) {
      if (visit(center+digit*step, depth+1, [a,b,c,d,e])) return true;
    }
    return false;
  }
  const F = form.map(BigInt);
  for (let x = 0n; x < p; x++) {
    if (visit(x,1,F)) return {ok:true,visits};
  }
  if (visit(0n,1,[...F].reverse())) return {ok:true,visits};
  return {ok:pending ? null : false,visits};
}
function parseForm(s){const f=Array(5).fill(0n);for(const v of s.replaceAll(' ','').replaceAll('-','+-').split('+').filter(Boolean)){const m=v.match(/^(-?[0-9]*)(?:\*?x(?:\^([0-4]))?)?$/);if(!m)throw Error('polynomial input '+v);const degree=v.includes('x')?Number(m[2]??1):0;f[4-degree]+=m[1]==='-'?-1n:m[1]===''?1n:BigInt(m[1]);}return f;}

function checkOrigin(j,F,G,B){
 const file=new URL('../../verification/signed-pairs-65-256/selmer-and-good/covers/'+j+'.log',import.meta.url);
 const lines=readFileSync(file,'utf8').split('\n');
 const matches=lines.flatMap(line=>{
   const m=line.match(/^\["form", (-?\d+), (\d+), (.*?), \[(.*?), /);
   if(!m || Number(m[1])!==j || String(parseForm(m[3]))!==String(F))return [];
   if(B!=='1'||String(parseForm(m[4].replaceAll('/y^2','')))!==String(G))throw Error('PARI abscissa mismatch');
   return [Number(m[2])];
 });
 if(matches.length!==1)throw Error('canonical input form missing or ambiguous');
}
const out=[];
for(const row of data){
 const {j}=row,F=row.F.map(BigInt),{G,B}=verifyCovariants(8782,j,F);
 if(process.argv.includes('--check-origin'))checkOrigin(j,F,G,B);
 const D=bounds(F,G.map(BigInt));if(D!==BigInt(row.D))throw Error('Bezout denominator');
 const counts=new Map();
 for(const n of row.factors){
   if(!Number.isSafeInteger(n)||n<2)throw Error('out-of-range prime');
   if(n%2===0&&n!==2)throw Error('factor not prime');
   for(let k=3;k*k<=n;k+=2)if(n%k===0)throw Error('factor not prime');
   counts.set(n,(counts.get(n)||0)+1);
 }
 if(row.factors.reduce((a,p)=>a*BigInt(p),1n)!==D)throw Error('incomplete denominator factors');
 let candidates=[1n];
 for(const [p,e] of counts){const past=[...candidates];let k=1n;for(let t=2;t<=e;t+=2){k*=BigInt(p)**2n;for(const h of past)candidates.push(h*k);}}
 const tests=new Map(row.tests);if(tests.size!==row.tests.length)throw Error('duplicate test');
 const retained=[],excluded=[];
 for(const h of candidates){
   const p=tests.get(String(h));if(!p){retained.push(String(h));continue;}
   const r=quarticOnly(F,h,p);if(r.ok!==false)throw Error('primitive p-adic survivor');
   excluded.push({h:String(h),p,disks:r.visits});tests.delete(String(h));
 }
 if(tests.size)throw Error('test for impossible input');
 out.push({j,D:String(D),squareDivisors:candidates.length,excluded,retained});
}
console.log(JSON.stringify(out,null,2));
