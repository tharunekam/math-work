import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
function verifyCurveChain(rows, target, onRow=()=>{}) {
  const need=(b,m)=>{if(!b)throw Error(m)};
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  function mod(a,n){a%=n;return a<0n?a+n:a}
  function pow(a,e,n){let v=1n;for(const bit of e.toString(2)){v=v*v%n;if(bit==="1")v=v*a%n}return v}
  function inverse(a,n){let r=n,b=a,x=0n,y=1n;while(b){let q=r/b;[r,b]=[b,r%b];[x,y]=[y,x-q*y]}need(r===1n,"projective denominator not invertible");return mod(x,n)}
  const cache=new Map();
  function looksPrime(n){if(n<2n)return false;for(let a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
    if(n%a===0n)return n===a;let e=n-1n,s=0;while(e%2n===0n){e/=2n;s++}let z=pow(a,e,n),ok=z===1n||z===n-1n;for(let i=1;i<s&&!ok;i++){z=z*z%n;ok=z===n-1n}if(!ok)return false}return true}
  function factor(n,arr){if(n===1n)return;if(looksPrime(n)){arr.push(n);return}let d=1n;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%p===0n){d=p;break}
    for(let c=1n;d===1n&&c<=32n;c++){let x=2n,y=2n;for(let k=0;k<350000;k++){x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;const z=gcd(x-y,n);if(z===n)break;if(z>1n){d=z;break}}}
    need(d>1n&&d<n&&n%d===0n,"unresolved terminal factor");factor(d,arr);factor(n/d,arr)}
  function lucas(n){if(cache.has(n))return;if(n===2n){cache.set(n,{n:"2",factors:[]});return}
    need(n>2n&&n%2n===1n,"bad terminal prime factor");let factors=[];factor(n-1n,factors);
    need(factors.reduce((v,p)=>v*p,1n)===n-1n,"incomplete Lucas factorization");
    const records=[];for(const p of new Set(factors)){lucas(p);let a=2n;while(a<2048n&&!(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/p,n)-1n,n)===1n))a++;
      need(a<2048n,"no Lucas witness");records.push([p.toString(),factors.filter(q=>q===p).length,a.toString()])}
    cache.set(n,{n:n.toString(),factors:records})}
  need(Array.isArray(rows)&&rows.length>0&&BigInt(rows[0][0])===target,"certificate root");
  let next=target,last=0n,largest=0;
  for(const [i,row] of rows.entries()){
    need(Array.isArray(row)&&row.length===5&&Array.isArray(row[4])&&row[4].length===2,"malformed curve");
    const [n,t,s,a0]=row.slice(0,4).map(BigInt),[px,py]=row[4].map(BigInt),a=mod(a0,n);
    need(n===next&&n>3n&&gcd(n,6n)===1n&&t*t<4n*n&&s>0n,"invalid chain or trace");
    const m=n+1n-t;need(m%s===0n,"inexact order cofactor");const q=m/s;
    const bnd=(q-1n)*(q-1n)+n, q1sq=(q+1n)*(q+1n);
    need(q>1n&&q1sq>n&&bnd*bnd>4n*q1sq*n,"Hasse inequality failed");
    const x=mod(px,n),y=mod(py,n),b=mod(y*y-(x*x%n)*x-a*x,n);
    need(gcd(4n*(a*a%n)*a+27n*b*b,n)===1n,"singular reduction");
    function mul(k,X,Y){
      need(k>0n,"positive scalar");let v=X,w=Y,z=1n;
      for(const bit of k.toString(2).slice(1)){
        const vv=v*v%n,ww=w*w%n,zz=z*z%n,w4=ww*ww%n;
        const D=4n*v*ww%n,E=(3n*vv+a*(zz*zz%n))%n;
        const nv=mod(E*E-2n*D,n),nw=mod(E*(D-nv)-8n*w4,n);
        z=2n*w*z%n;v=nv;w=nw;
        if(bit==="1"){
          const z2=z*z%n,h=mod(X*z2-v,n),r=mod(Y*(z*z2%n)-w,n),h2=h*h%n,h3=h2*h%n,V=v*h2%n;
          const nx=mod(r*r-h3-2n*V,n),ny=mod(r*(V-nx)-w*h3,n);
          z=z*h%n;v=nx;w=ny;
        }
      }
      // Every intermediate Z is a factor of the next (doubling Z'=2YZ; mixed addition Z'=ZH).
      // A unit final Z certifies that all of the field formulas used were valid at every prime divisor.
      const inv=inverse(z,n),inv2=inv*inv%n;
      return [v*inv2%n,w*(inv2*inv%n)%n];
    }
    const [qx,qy]=mul(s,x,y);
    need(mod(qy*qy-(qx*qx%n)*qx-a*qx-b,n)===0n,"bad cofactor point");
    const [rx,ry]=mul(q-1n,qx,qy);
    need(rx===qx&&mod(ry+qy,n)===0n,"(q-1)Q differs from -Q");
    next=q;last=q;largest=Math.max(largest,n.toString(2).length);onRow(i,n,q);
  }
  need(last<2n**64n,"incomplete ECPP chain");
  lucas(last);
  return {curve_rows:rows.length,root_bits:largest,leaf_decimal:last.toString(),terminal_lucas_proof:[...cache.values()]};
}

// Usage: node verify-ecpp.mjs receipt.json certificate.gp.gz frozen-positive.json
const [receiptPath,certPath,coverPath]=process.argv.slice(2);
const rec=JSON.parse(readFileSync(receiptPath,'utf8')), coverBytes=readFileSync(coverPath);
const digest=(alg,bytes)=>createHash(alg).update(bytes).digest('hex');
const blob=digest('sha1',Buffer.concat([Buffer.from('blob '+coverBytes.length+'\0'),coverBytes]));
if(blob!=='e609428ed101cae43f3ca0b56fc749f641ba6282')throw Error('wrong frozen cover');
const cover=JSON.parse(coverBytes),N=BigInt(rec.target_decimal),P=BigInt(rec.prime_decimal),M=BigInt(rec.modulus_decimal);
const coords=[[2n,1n],...cover.base.residues.map(v=>v.map(BigInt)),
    ...cover.rules.map(v=>[BigInt(v.modulus),BigInt(v.residue)])];
let prod=1n;
for(const[q,r]of coords){
    let a=prod,b=q;while(b)[a,b]=[b,a%b];
    if(a!==1n||q<2n||r<0n||r>=q||N%q!==r)throw Error('bad CRT coordinate');prod*=q;
}
if(prod!==M||N<=0n||N>=M||M.toString(2).length!==6286||N.toString(2).length!==6286)throw Error('least positive representative');
let f=0n,y=1n;for(let i=0;i<rec.s;i++)[f,y]=[y,f+y];
let c=1n;for(let i=1n;i<=BigInt(rec.t);i++)c=c*2n*(2n*i-1n)/(i+1n);
if(!Number.isSafeInteger(rec.s)||!Number.isSafeInteger(rec.t)||rec.s<2||rec.t<6||
    P<=2n||!(P&1n)||P+c+f!==N||rec.catalan_decimal!==c.toString()||rec.fibonacci_decimal!==f.toString())
    throw Error('registered sum');
const packed=readFileSync(certPath),raw=gunzipSync(packed);
if(packed.length!==rec.compressed_bytes||raw.length!==rec.raw_bytes||
    digest('sha256',packed)!==rec.compressed_sha256||digest('sha256',raw)!==rec.certificate_sha256)throw Error('evidence digest');
const rows=JSON.parse(raw.toString('ascii').replace(/-?\d+/g,x=>'"'+x+'"'));
const proof=verifyCurveChain(rows,P);
console.log(JSON.stringify({status:"independently_verified_elliptic_curve_chain_and_registered_sum",
    target_bits:N.toString(2).length,prime_bits:P.toString(2).length,s:rec.s,t:rec.t,
    checked_crt_coordinates:coords.length,certificate_sha256:rec.certificate_sha256,...proof},null,2));
