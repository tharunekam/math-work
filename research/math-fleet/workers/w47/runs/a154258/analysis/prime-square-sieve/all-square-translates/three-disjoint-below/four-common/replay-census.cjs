function verify(input,lo=input.lo,hi=input.hi){
 if(lo<input.lo||hi>input.hi||lo>hi)throw Error('subrange');
 const table=new Uint8Array(hi+10);table.fill(1,2);for(let d=2;d*d<table.length;d++)if(table[d])for(let n=d*d;n<table.length;n+=d)table[n]=0;
 const primes=[];for(let n=2;n<table.length;n++)if(table[n])primes.push(n);
 const tree=new Map;
 function power(g,e,n){let a=BigInt(g),b=BigInt(e),mod=BigInt(n),r=1n;for(;b;b/=2n,a=a*a%mod)if(b%2n)r=r*a%mod;return r}
 function factor(n){const ps=[];for(const p of primes){if(p*p>n)break;while(n%p===0){ps.push(p);n/=p}}if(n>1)ps.push(n);return ps}
 function certify(n){if(tree.has(n))return true;if(n<=10000){if(!table[n])return false;tree.set(n,[n,0,[]]);return true}const ps=factor(n-1),un=[...new Set(ps)];
  if(!un.every(certify)||ps.reduce((a,b)=>a*b,1)!==n-1)return false;
  for(let g=2;g<300;g++){if(power(g,n-1,n)!==1n)return false;if(un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}}
  for(let g=300;g<n;g++)if(power(g,n-1,n)===1n&&un.every(p=>power(g,(n-1)/p,n)!==1n)){tree.set(n,[n,g,ps]);return true}return false}

 const odds=[2,3,11,27],F=[0,1],cap=hi*hi+27;while(F.at(-1)<=cap)F.push(F.at(-1)+F.at(-2));
 const S=new Map;
 for(let i=2;F[i]<=cap;i++)for(let j=2;F[i]+F[j]**2<=cap;j++){if(!(F[i]%2||F[j]%2))continue;const u=F[i]+F[j]**2;if(!S.has(u))S.set(u,[i,j])}
 const diffs=new Map;
 for(const u of S.keys())for(const a of odds){const d=u-a;if(d%2||diffs.has(d))continue;
  const allowed=odds.filter(h=>S.has(d+h));if(allowed.length>=2)diffs.set(d,allowed)
 }
 const hits=new Map(input.covered),misses=new Map(input.isolated.map(q=>[q.m,q.all_proper_divisors]));
 if(hits.size!==input.covered.length||misses.size!==input.isolated.length)throw Error('duplicate root');
 function rootPrime(m){if(m<2)return false;for(let k=2;k*k<=m;k++)if(m%k===0)return false;return true}
 const output=[],exceptions=[];let nr=0,seen=0;
 for(let m=lo;m<=hi;m++){const H=hits.has(m),N=misses.has(m);if(Number(H)+Number(N)!==Number(rootPrime(m)))throw Error('root partition '+m);if(!H&&!N)continue;nr++;
  const C=m*m;if(H){const d=hits.get(m),P=C-d;if(!diffs.has(d)||P<3||P%2!==1||!certify(P))throw Error('shared prime '+m);output.push([m,d]);continue}
  const factors=new Map(misses.get(m));let needed=0;
  for(const [d,labels] of diffs){const P=C-d;if(P<3)continue;needed++;const k=factors.get(d);
    if(!Number.isSafeInteger(k)||k<=1||k>=P||P%k!==0)throw Error('unexcluded common prime '+m+' '+d);seen++}
  if(needed!==factors.size)throw Error('excess exclusion');
  const examples=odds.map(h=>{
   for(const [u,[i,j]] of S){const P=C+h-u;if(P<=2||P%2!==1)continue;
    let small=false;for(const q of primes){if(q>200||q*q>P)break;if(P%q===0){small=true;break}}if(small)continue;
    if(power(2,P-1,P)!==1n||!certify(P))continue;
    if(P+F[i]+F[j]**2!==C+h||!(F[i]%2||F[j]%2))throw Error('equation');return [h,P,i,j]
   }throw Error('empty individual prime set '+m+' '+h)
  });if(new Set(examples.map(v=>v[1])).size!==4)throw Error('common prime at exception');
  exceptions.push({m,examples,possible_common_residuals:needed})
 }
 return {lo,hi,roots:nr,shared:output.length,isolated:exceptions,checked_proper_factors:seen,positive_lucas_nodes:tree.size,certificates:[...tree.values()],exit:0}
}
module.exports={verify};
if(require.main===module){const fs=require('node:fs'),r=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(verify(r,Number(process.argv[3])||r.lo,Number(process.argv[4])||r.hi)))}
