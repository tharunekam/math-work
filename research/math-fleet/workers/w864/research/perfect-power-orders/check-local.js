'use strict';
function check(bundle) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
  function power(a,m,n){let v=1n;for(const bit of m.toString(2)){v=v*v%n;if(bit==='1')v=v*a%n;}return v;}
  const proven=new Set([2n]);
  function prime(p){
    if(proven.has(p))return;
    const c=bundle.memo[p];if(!c||p<3n)throw Error('missing prime record');
    const fs=c.factors.map(BigInt),a=BigInt(c.a);
    if(fs.reduce((x,y)=>x*y,1n)!==p-1n||power(a,p-1n,p)!==1n)throw Error('Fermat');
    for(const l of new Set(fs)){prime(l);if(gcd(power(a,(p-1n)/l,p)-1n,p)!==1n)throw Error('Lucas');}
    proven.add(p);
  }
  for(const R of bundle.rows){
    const t=BigInt(R.t),q=BigInt(R.q),p=BigInt(R.p),two=BigInt(R.pow2);
    prime(p);
    const n=(4n<<t)*q;
    if(power(2n,n,p)!==p-1n||two<1n||(two&(two-1n))!==0n||(p-1n)%two!==0n||((p-1n)/two)%2n!==1n)throw Error('bad cyclotomic data');
    const r=power(3n,two,p);
    if(r===1n||r!==BigInt(R.rem))throw Error('bad obstruction');
  }
  for(const p of [17n,257n,65537n])prime(p);
  return {rows:bundle.rows.length,primes:proven.size};
}
if(require.main===module)console.log(JSON.stringify(check(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8')))));
