'use strict';
const isPrime = x => x>=2 && Array.from({length:Math.floor(Math.sqrt(x))-1},(_,i)=>i+2).every(p=>x%p);
const residue = (x,m) => (x%m+m)%m;
const stats = {cases:0, prime_cases:0, compressed_cases:0, low_union_cases:0, paths_reconstructed:0, cases_with_all_paths_reconstructed:0};
function check(n,k,mode,pattern,trace) {
  const ds=Array.from({length:n},(_,i)=>i+1).filter(d=>mode==='all' || (d*2>n&&isPrime(d)));
  const m=n*k, L=2*Math.floor(k/2), ell=L/2;
  const start = d => pattern===0?0:pattern===1?-(ell-1)*d:pattern===2?(d*d)%n-Math.ceil(m/2):
    (d*65537 + (d*d%251)*1234567)*(pattern-2)*(d%2===0?-1:1);
  const original=new Set(), B=new Set(), U=new Set(), right=new Map(), left=[];
  for(const d of ds) for(let j=0;j<k;j++) original.add(start(d)+j*d);
  for(const x of original) { const z=residue(x,m); B.add(z); B.add(z+m); }
  if(B.size>2*original.size) throw Error('two-lift cardinality');
  for(const d of ds) {
    const a=residue(start(d),m);
    for(let j=0;j<k;j++) if(!B.has(a+j*d)||a+j*d>=2*m) throw Error('lifted progression');
    for(let e=0;e<2;e++) {
      const id=left.length, xs=[];
      for(let j=0;j<ell;j++) { const y=a+(2*j+e)*d; xs.push(y); U.add(y);
        if(!right.has(y))right.set(y,[]);right.get(y).push(id); }
      left.push({d,a,xs});
    }
  }
  const P=ds.length, u=U.size, deg2=Array.from(right.values()).reduce((s,x)=>s+x.length*(x.length-1),0);
  const T=(ell-1)*deg2;
  let K=0;
  for(let t=1;t<=2*m;t++)K=Math.max(K,ds.filter(d=>t%d===0).length);
  const E=ds.reduce((acc,d)=>{const counts=new Map();for(const x of U)counts.set(x%d,(counts.get(x%d)||0)+1);
    return acc+Array.from(counts.values()).reduce((v,c)=>v+c*c,0);},0);
  if(T*u<(ell-1)*((P*L)**2-P*L*u))throw Error('Cauchy lower bound');
  if(E>P*u+K*u*(u-1))throw Error('residue pair bound');
  if(BigInt(T)**2n>2n*BigInt(K*E)**2n)throw Error('path upper bound');
  if(2*u<=P*L){stats.low_union_cases++;
    if(8*T*u<P*P*L**3)throw Error('low-union rearrangement');}
  if(trace){
    const fiber=new Map();let npaths=0;
    for(const [v,neighbors] of right) for(const first of neighbors)for(const middle of neighbors)if(first!==middle){
      const {d,a}=left[first];
      for(const w of left[middle].xs)if(w!==v){
        npaths++;
        const x=(v+w)/2;
        if(!Number.isInteger(x)||!U.has(x)||residue(w-(2*x-a),d)!==0)throw Error('midpoint reconstruction');
        const key=((d*(2*m)+x)*(2*m)+w);
        fiber.set(key,1+(fiber.get(key)||0));if(fiber.get(key)>K)throw Error('fiber bound');
      }
    }
    if(npaths!==T)throw Error('exact path count');
    stats.paths_reconstructed+=T;stats.cases_with_all_paths_reconstructed++;
  }
  stats.cases++; if(mode==='primes')stats.prime_cases++;if(pattern>=3)stats.compressed_cases++;
}
for(const n of [3,6,12,23,40,61])for(const k of [4,5,6,9,16,24,40])
 for(const mode of ['primes','all'])for(const pattern of [0,1,2,3,4])
  check(n,k,mode,pattern,n<=23&&k<=16);
console.log(JSON.stringify(stats,null,2));
