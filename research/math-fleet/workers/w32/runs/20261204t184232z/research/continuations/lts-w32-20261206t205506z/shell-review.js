function review(s){
 const A=s.A.map(z=>z.map(BigInt)),B=s.B.map(z=>z.map(BigInt)),ps=s.primes.map(BigInt), e=BigInt(s.e), hist=new Map(), expected=new Map(s.histogram.map(([n,c])=>[BigInt(n),c]));
 const ng=z=>z[0]*z[0]+z[1]*z[1], gcd=(x,y)=>y===0n?x:gcd(y,x%y);
 if(A.length!==s.n||B.length!==s.n||new Set(A.concat(B).map(z=>z.join(":"))).size!==2*s.n)throw Error("cardinality");
 let g=0n,pairs=0,tests=0,mixedSupport=new Set();
 for(const a of A)for(const b of B){
  const N=ng(a)+ng(b)-2n*(a[0]*b[0]+a[1]*b[1]);let mask=0;
  for(let i=0;i<6;i++){let q=N,t=0n;while(q%ps[i]===0n){q/=ps[i];t++}if(t>=e)mask|=1<<i;tests++}
  if(!(mask&7)||!(mask&56))throw Error("cover");mixedSupport.add(mask);g=gcd(g,N);hist.set(N,(hist.get(N)||0)+1);pairs++;
 }
 if(hist.size!==expected.size||g.toString()!==s.gcd||[...hist].some(([d,c])=>expected.get(d)!==c))throw Error("histogram");
 return {scope:[s.pi,s.e,s.s],pairs,tests,entries:hist.size,supports:mixedSupport.size,gcd:String(g)};
}
const fs=require('fs'); for(const path of process.argv.slice(2)) console.log(JSON.stringify(review(JSON.parse(fs.readFileSync(path,'utf8')))));
