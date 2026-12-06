'use strict';

// Exact arithmetic behind the forbidden Fermat index and its 3-adic obstruction.
function primeByTrial(n) {
  if(n<2n) return false;
  for(let d=2n;d*d<=n;++d) if(n%d===0n) return false;
  return true;
}
function gcd(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a;
}
function run() {
  const q=274177n, f6=(1n<<64n)+1n;
  if(!primeByTrial(q) || f6%q!==0n || f6/q<=1n || (q-1n)%9n!==0n)
    throw Error('F6 certificate failed');
  // Check finite and cofinite comparison denominators and both tail bounds
  // on every allowed head up to index 6 at scale N=128. Composite F5 is
  // deliberately allowed to check the larger class used in the theorem.
  const N=128n, scale=1n<<N, tailScale=scale*scale;
  let cases=0;
  for(let mask=0;mask<64;mask++) {
    let num=1n,den=1n;
    for(let j=0;j<6;j++) if((mask>>j)&1) {
      const p=1n<<(1n<<BigInt(j));
      num*=p+1n; den*=p;
    }
    const finiteDen=den/gcd(num,den), fullNum=num*scale, fullDen=den*(scale-1n);
    if(finiteDen>scale || fullDen/gcd(fullNum,fullDen)>scale) throw Error('denominator');
    // If the N digit is off, the excess is at most head/(2^(2N)-1).
    if(num*tailScale>3n*den*(tailScale-1n)) throw Error('missing-digit tail');
    // If on, the gap to completion is at most completion/2^(2N).
    if(fullNum>3n*fullDen) throw Error('selected-digit tail');
    cases++;
  }
  return {fermatIndex:6,fermatNumber:String(f6),primeFactor:String(q),
    cofactor:String(f6/q),primeByTrial:primeByTrial(q),qMinusOneOverNine:String((q-1n)/9n),
    testedHeads:cases,N:String(N)};
}
if(require.main===module) console.log(JSON.stringify(run(),null,2));
module.exports={run};
