// Audit the constructive Wilson CRT spacing bound with integer arithmetic.
function inverse(a,m) {
  let x=1n,y=0n,b=m;
  while(b) { const q=a/b; [a,b]=[b,a%b]; [x,y]=[y,x-q*y]; }
  if(a!==1n) throw Error("noncoprime input");
  return (x%m+m)%m;
}
function crtWitness(ps) {
  const n=BigInt(ps.length), D=ps.reduce((a,p)=>a*p,1n);
  let x=D-1n;
  const representatives=[x];
  for(const p of ps) {
    const q=D/p;
    x=(x+q*inverse(q%p,p))%D;
    representatives.push(x);
  }
  if(x!==0n || new Set(representatives).size!==ps.length+1) throw Error("chain endpoints");
  representatives.sort((a,b)=>a<b?-1:a>b?1:0);
  let g=D;
  for(let i=1;i<representatives.length;++i) {
    const h=representatives[i]-representatives[i-1];
    if(h<g) g=h;
  }
  if(g<2n || n*g>D-1n) throw Error("gap");
  const right=g*(g+1n)%D===0n, left=(g-1n)*g%D===0n;
  if(!right&&!left) throw Error("mixed signs");
  const r=left?g-1n:g;
  if(r<1n || n*r>=D || r*(r+1n)%D!==0n) throw Error("witness");
  return {D,g,r};
}
function run() {
  const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].map(BigInt);
  const bySize=[], examples=[];
  let families=0,oddRefinements=0,signImprovements=0;
  let best={ratio:0,primes:[]};
  for(let mask=1;mask<2**primes.length;++mask) {
    const fs=primes.filter((p,i)=>mask&(1<<i)), n=fs.length;
    if(n<2) continue;
    const {D,g,r}=crtWitness(fs);
    families++;
    if(g!==r) ++signImprovements;
    bySize[n]??={size:n,supports:0,improvedByRemovingTwo:0};
    ++bySize[n].supports;
    if(fs[0]===2n && n>=3) {
      const out=crtWitness(fs.slice(1));
      if(2n*BigInt(n-1)*out.r+2n>D || out.r*(out.r+1n)%D!==0n) throw Error("automatic factor two");
      ++oddRefinements;
      if(out.r<r) ++bySize[n].improvedByRemovingTwo;
    }
    const ratio=Number(BigInt(n)*r)/Number(D-1n);
    if(ratio>best.ratio) best={ratio,primes:fs.map(Number),D:String(D),gap:String(g),witness:String(r)};
    if(n===primes.length || mask===7 || mask===31 || mask===255)
      examples.push({primes:fs.map(Number),D:String(D),gap:String(g),witness:String(r)});
  }
  return {families,oddRefinements,positiveGapsUsingPredecessor:signImprovements,
    bySize:bySize.filter(Boolean),largestObservedNormalizedWitness:best,examples};
}

console.log(JSON.stringify(run(),null,2));
