import {readFileSync,writeFileSync} from 'node:fs';
import {gzipSync,gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
function powmod(a,e,n) {
  let v=1n;
  for (a%=n;e>0n;e>>=1n,a=a*a%n) if (e&1n) v=v*a%n;
  return v;
}
function isPrime(n) {
  if (n>=2n**64n) throw Error('outside 64-bit deterministic range');
  if(n<2n) return false;
  if(n%2n===0n) return n===2n;
  let e=n-1n,h=0;
  while((e&1n)===0n){e>>=1n;++h;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n) continue;
    let z=powmod(a,e,n);
    if(z===1n||z===n-1n) continue;
    for(let i=1;i<h&&z!==n-1n;i++) z=z*z%n;
    if(z!==n-1n) return false;
  }
  return true;
}

function gcdBig(a,b){while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;}
function absBig(n){return n<0n?-n:n;}
function rho(n) {
 for(const small of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n])if(n%small===0n)return small;
 for(let c=1n;;++c){
  let y=2n,x=0n,ys=0n,g=1n,r=1;
  const f=v=>(v*v+c)%n;
  while(g===1n&&r<=1048576){
   x=y;for(let j=0;j<r;j++)y=f(y);
   for(let k=0;k<r&&g===1n;k+=64){
    ys=y;let prod=1n;
    for(let j=0;j<Math.min(64,r-k);j++){y=f(y);prod=prod*absBig(x-y)%n}
    g=gcdBig(prod,n);
   }
   r*=2;
  }
  if(g===n){for(let j=0;j<1048576&&g===n;j++){ys=f(ys);const z=gcdBig(absBig(x-ys),n);if(z!==1n)g=z;}}
  if(g>1n&&g<n)return g;
 }
}

function primeFactors(n) {
 const out=[];function split(a){if(a===1n)return;if(isPrime(a)){out.push(a);return}const z=rho(a);split(z);split(a/z);}
 split(n);out.sort((a,b)=>a<b?-1:a>b?1:0);
 const result=[];for(const q of out){if(result.length&&result.at(-1)[0]===q)result.at(-1)[1]++;else result.push([q,1]);}
 return result;
}

const primes=[];for(let n=2;n<=997;n++)if(!primes.some(p=>n%p===0))primes.push(n);
function witnesses(k,F,exact){
 const p=278460n*BigInt(k)+1n, f=BigInt(F), x=(p+f)/5n, P=Number(p%f);
 let a0=null,a1=null;const rx=new Map([[1,1n]]);
 function scan(d){const r=Number(d%f);if(!a0){const a=rx.get((F-r)%F);if(a!==undefined)a0=[a,d]}
 if(!a1){const a=rx.get((F-(P*r)%F)%F);if(a!==undefined)a1=[a,d];else for(const [z,b] of rx)if((r+P*z)%F===0){a1=[d,b];break}}}
 function fac(q){for(const [r,d] of [...rx]){const a=q*d,z=Number(a%f);if(!rx.has(z)){rx.set(z,a);scan(a)}if(a0&&a1)return}}
 scan(1n);
 if(exact){for(const [q,e] of primeFactors(x))for(let i=0;i<e&&(!a0||!a1);i++)fac(q)}else {let z=x;for(const Q of primes){if(a0&&a1)break;const t=BigInt(Q);if(t*t>z)break;while(z%t===0n){z/=t;fac(t);if(a0&&a1)break}}if(!(a0&&a1)&&z>1n)fac(z)}
 function validated(a,b,j){if(x%a||x%b||a<=0n||b<=0n||(a+(j?p:1n)*b)%f)throw Error('invalid witness');return [F,String(a),String(b),j]}
 return [a0&&validated(...a0,0),a1&&validated(...a1,1)];
}
function classify(keys){
 const rows=[];for(const k of keys){let first=null,any=null;for(let F=4;F<=179&&(!first||!any);F+=5){const [a,b]=witnesses(k,F,false);if(!any&&(a||b))any=a||b;if(!first&&a)first=a}
 if(!first||!any){for(let F=4;F<=179&&(!first||!any);F+=5){const [a,b]=witnesses(k,F,true);if(!any&&(a||b))any=a||b;if(!first&&a)first=a}}
 if(!first||!any)throw Error('uncovered '+k);
 rows.push([k,first,any]);}return rows;}
function certifyPrimes(proof,n) {
 const key=String(n);if(proof[key])return;
 if(n===2n){proof[key]={};return;}
 const fac=primeFactors(n-1n);for(const [q] of fac)certifyPrimes(proof,q);
 let a=2n;while(powmod(a,n-1n,n)!==1n||fac.some(([q])=>gcdBig(powmod(a,(n-1n)/q,n)-1n,n)!==1n))a++;
 proof[key]={base:String(a),factors:fac.map(([q,e])=>[String(q),e])};
}

function allDivisors(factors) {
 let ds=[1n];
 for(const [q,e] of factors){const prev=ds.slice();let z=1n;for(let i=0;i<e;i++){z*=q;for(const d of prev)ds.push(z*d)}}
 return ds;
}
function certifyBounds(rows,keys){
 const hist=[{},{}],peaks=[[],[]];let csv='k,first_F,first_a,first_b,either_F,either_a,either_b,either_branch\n';
 for(let i=0;i<rows.length;i++){const [k,F1,F2]=rows[i];if(k!==keys[i])throw Error('index order');const p=278460n*BigInt(k)+1n;
  for(const [j,r] of [F1,F2].entries()){const [gap,A,B,b]=r,F=BigInt(gap),x=(p+F)/5n,a=BigInt(A),c=BigInt(B),s=(a+(b?p:1n)*c)/F,y=p*(x/a)*s,z=(b?1n:p)*(x/c)*s;
   if(F<1n||F>BigInt([69,54][j])||5n*x-p!==F||5n*x>3n*p||a<=0n||c<=0n||x%a||x%c||(a+(b?p:1n)*c)%F||(!j&&b!==0)||![0,1].includes(b)||x>=y||x>=z||y===z||5n*x*y*z!==p*(x*y+x*z+y*z))throw Error('false upper at '+k);
   hist[j][gap]=(hist[j][gap]||0)+1;if(gap===[69,54][j])peaks[j].push({k,p:String(p),gap,x:String(x),a:A,b:B,branch:b});
  }csv+=[k,...F1.slice(0,3),...F2].join(',')+'\n';
 }
 const primes={},lower=[];
 for(let j=0;j<2;j++){
  if(peaks[j].length!==1)throw Error('wrong extremal count');const h=peaks[j][0],p=BigInt(h.p),eliminated=[];
  for(let gap=4;gap<h.gap;gap+=5){const F=BigInt(gap),x=(p+F)/5n,fs=primeFactors(x);
   const ds=allDivisors(fs);for(const [q] of fs)certifyPrimes(primes,q);let trials=0;
   for(const a of ds)for(const b of ds){if((a+b)%F===0n||(j===1&&(a+p*b)%F===0n))throw Error('smaller witness');trials++;}
   eliminated.push({gap,x:String(x),factors:fs.map(([q,e])=>[String(q),e]),divisors:ds.length,orderedPairs:trials});
  }lower.push({mode:j===0?'first':'either',extremizer:h,eliminated});
 }
 return {csv,report:{scope:'Nonunit 25-mask Sierpinski census through 10^17',rows:rows.length,firstGap:69,eitherGap:54,denominatorCounts:[14,11],firstOnlyRows:firstCount(rows),upperHistograms:hist,lower,primality:primes}};
}
function firstCount(rows){return rows.filter(r=>r[2][3]===0).length;}

const [input,prefix]=process.argv.slice(2);if(!prefix)throw Error('node weighted-windows.mjs sharp-offset.csv.gz weighted-window');
const sha=x=>createHash('sha256').update(x).digest('hex'),previous=gunzipSync(readFileSync(input));
if(sha(previous)!=='5a2537022e4caf3a70f452879127c08b9f42c844d175a02da8a80dd903fde618')throw Error('unexpected input table');
const old=previous.toString('ascii').trimEnd().split('\n').slice(1).map(l=>l.split(','));const keys=old.map(z=>Number(z[0])),rows=classify(keys);
for(let i=0;i<rows.length;i++){const r=rows[i],F=Number(old[i][1]);for(let j=1;j<=2;j++)if(F<r[j][0])r[j]=[F,old[i][2],'1',0];
 if(r[1][0]<=64&&r[2][0]<=49)continue;let z0=null,z1=null;
 for(let G=4;G<=Math.max(r[1][0],r[2][0])&&(!z0||!z1);G+=5){const [a,b]=witnesses(r[0],G,true);if(!z0&&a)z0=a;if(!z1&&(a||b))z1=a||b;}
 if(!z0||!z1)throw Error('exhaustive rerun lost coverage');r[1]=z0;r[2]=z1;
}
const {csv,report}=certifyBounds(rows,keys);report.rowsSHA256=sha(csv);report.csvBytes=Buffer.byteLength(csv);writeFileSync(prefix+'.csv.gz',gzipSync(csv,{level:9}));writeFileSync(prefix+'.json',JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify({rows:rows.length,bounds:[69,54],sha:report.rowsSHA256,extremizers:report.lower.map(r=>r.extremizer.p)}));
