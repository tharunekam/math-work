// Integer arithmetic is exact throughout the declared coefficient and input bounds.
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function inverse(a,p) {
  let r=a,s=p,x=1,y=0;
  while (s) {
    const q=Math.floor(r/s);
    [r,s]=[s,r-q*s]; [x,y]=[y,x-q*y];
  }
  if (r!==1) throw Error('Noninvertible sieve slope');
  return (x%p+p)%p;
}
function squareRoot(n) {
  if (n<2n) return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  while (true) {
    const next=(x+n/x)/2n;
    if (next>=x) return x;
    x=next;
  }
}
function primeList(limit) {
  const composite=new Uint8Array(limit+1), primes=[];
  for (let p=2;p<=limit;p++) {
    if(composite[p]) continue;
    primes.push(p);
    for(let j=p*p;j<=limit;j+=p) composite[j]=1;
  }
  return primes;
}
function kernel(line,c) {
  const v=line.square[c];
  const r=v===0?1:v===255?line.large.get(c):v;
  return (1+line.height*c)/(r*r);
}
function sieveBlock(line,lo,hi) {
  const h=line.height, count=hi-lo;
  const remainders=Float64Array.from({length:count},(_,i)=>1+h*(lo+i));
  const kernels=new Float64Array(count).fill(1);
  line.factors=Array.from({length:count},()=>[]);
  for(const [p,residue] of line.progressions) {
    if (p*p>1+h*(hi-1)) break;
    for(let j=(residue-lo%p+p)%p;j<count;j+=p) {
      let odd=false;
      while(remainders[j]%p===0) { remainders[j]/=p; odd=!odd; }
      if(odd) { kernels[j]*=p; line.factors[j].push(p); }
    }
  }
  for(let j=0;j<count;j++) {
    if(remainders[j]>1) {
      kernels[j]*=remainders[j];
      line.factors[j].push(remainders[j]);
    }
    const value=1+h*(lo+j), root=Math.round(Math.sqrt(value/kernels[j]));
    if(root*root*kernels[j]!==value) throw Error('Squarefree kernel');
    if(root>1) line.square[lo+j]=Math.min(root,255);
    if(root>=255) line.large.set(lo+j,root);
  }
}
function isSquareAt(line,a,b,c) {
  const A=kernel(line,a), B=kernel(line,b), C=kernel(line,c), g=gcd(A,C);
  const unit=A/g;
  return B%unit===0 && B/unit===C/g;
}
function shorterProgression(selected,c,other,steps) {
  let height=0, desired=0;
  for(const line of selected) {
    const A=kernel(line,c), B=kernel(line,other), common=gcd(A,B);
    const u=A/common,v=B/common,bound=1+line.height*(c-1);
    if(u>bound/v) return null;
    const k=u*v;
    let n=Math.floor(Math.sqrt(bound/k));
    while(k*(n+1)*(n+1)<=bound) n++;
    while(k*n*n>bound) n--;
    if(n<steps) { steps=n; height=line.height; desired=k; }
  }
  return {steps,height,desired};
}
function anyThreeCensus(heights,ceiling,blockSize=10000) {
  if(!Array.isArray(heights)||heights.length<3||new Set(heights).size!==heights.length||
     heights.some(h=>!Number.isSafeInteger(h)||h<1)||!Number.isSafeInteger(ceiling)||
     ceiling<3||ceiling*ceiling>Number.MAX_SAFE_INTEGER||Math.max(...heights)*ceiling>Number.MAX_SAFE_INTEGER-1||
     !Number.isInteger(blockSize)||blockSize<1) throw Error('Invalid integer range');
  const primes=primeList(Math.floor(Math.sqrt(1+Math.max(...heights)*ceiling))+1);
  const lines=heights.map(height=>({
    height, square:new Uint8Array(ceiling+1),large:new Map(),
    progressions:primes.filter(p=>p<=Math.floor(Math.sqrt(1+height*ceiling))+1&&height%p)
      .map(p=>[p,p-inverse(height%p,p)])
  }));
  const found=new Set();
  const stats={heights,ceiling,largestCoefficients:0,anchorSets:0,productLimitSurvivors:0,
    divisions:0,coefficientPairs:0,thirdFactorChecks:0,triples:[]};

  function record(selected,a,b,c) {
    if(!selected.every(line=>isSquareAt(line,a,b,c))) return;
    const abc=[a,b,c], key=abc.join(',');
    if(found.has(key)) return;
    found.add(key); stats.thirdFactorChecks++;
    const marks=[];
    for(const line of lines) {
      if(!isSquareAt(line,a,b,c)) continue;
      const x=BigInt(line.height), value=abc.reduce((z,k)=>z*(1n+BigInt(k)*x),1n);
      const root=squareRoot(value);
      if(root*root!==value) throw Error('Unverified cubic ordinate');
      marks.push([line.height,String(root)]);
    }
    stats.triples.push({abc,marks});
  }
  function differences(selected,c,d,e) {
    stats.divisions++;
    for(let db=d;db<c;db+=d) {
      const range=shorterProgression(selected,c,c-db,Math.floor((c-1)/e));
      if(!range) continue;
      for(let t=1;t<=range.steps;t++) {
        let da=e*t;
        if(range.height) {
          const top=range.desired*t*t-1;
          if(top%range.height) continue;
          const candidate=top/range.height;
          if(candidate<1||candidate>=c) continue;
          da=c-candidate;
          if(da%e) continue;
        }
        if(db===da||(d===e&&da<db)) continue;
        stats.coefficientPairs++;
        record(selected,c-Math.max(da,db),c-Math.min(da,db),c);
      }
    }
  }
  function split(selected,c,factors,product) {
    function visit(i,d) {
      if(i===factors.length) {
        const e=product/d;
        if(e<c&&e<=d) differences(selected,c,d,e);
        return;
      }
      visit(i+1,d);
      if(d<=(c-1)/factors[i]) visit(i+1,d*factors[i]);
    }
    visit(0,1);
  }
  for(let lo=1;lo<=ceiling;lo+=blockSize) {
    const hi=Math.min(ceiling+1,lo+blockSize);
    for(const line of lines) sieveBlock(line,lo,hi);
    for(let c=Math.max(3,lo);c<hi;c++) {
      stats.largestCoefficients++;
      const bound=(c-1)*(c-1);
      const active=lines.filter(line=>line.factors[c-lo].every(p=>p<c));
      for(let i=0;i<active.length;i++) for(let j=0;j<i;j++) {
        const X=kernel(active[i],c),Y=kernel(active[j],c),u=X/gcd(X,Y);
        if(u>bound/Y) continue;
        const xy=u*Y;
        for(let k=0;k<j;k++) {
          stats.anchorSets++;
          const Z=kernel(active[k],c),v=Z/gcd(xy,Z);
          if(xy>bound/v) continue;
          const selected=[active[i],active[j],active[k]];
          const factors=[...new Set(selected.flatMap(line=>line.factors[c-lo]))].sort((a,b)=>b-a);
          stats.productLimitSurvivors++;
          split(selected,c,factors,xy*v);
        }
      }
    }
  }
  return stats;
}

export {anyThreeCensus};
