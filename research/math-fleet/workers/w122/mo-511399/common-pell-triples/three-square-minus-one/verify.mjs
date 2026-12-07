function belowSquareSearch(Amax,xFirst,xLast) {
 const limit=2*Amax,composite=new Uint8Array(limit+1),primes=[];
 for(let p=2;p<=limit;p++)if(!composite[p]){primes.push(p);for(let i=p*p;i<=limit;i+=p)composite[i]=1;}
 const n=Amax+1,work=new Float64Array(n),kernel=new Float64Array(n),rare=new Uint32Array(n);
 let good=0,outputs=0,pairTests=0,allMarks=[];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 const roots=new Map();for(const p of primes){let r=new Int32Array(p).fill(-1);for(let j=0;2*j<=p;j++)r[j*j%p]=j;roots.set(p,r);}
 const limitValue=xLast*(Amax*Amax-1)+1;if(!Number.isSafeInteger(limitValue))throw Error('integer domain');
 for(let x=xFirst;x<=xLast;x++){
  if(x===1)continue;
  const ids=[],buckets=new Map(),hits=[];
  for(let a=2;a<=Amax;a++){work[a]=x*(a*a-1)+1;kernel[a]=1;rare[a]=1;}
  for(const p of primes){
   const xp=x%p;if(!xp)continue;let u=1,v=0,h=xp,k=p;while(k){const q=Math.floor(h/k);[h,k]=[k,h-q*k];[u,v]=[v,u-q*v];}const target=((1-u)%p+p)%p;
   const r=roots.get(p)[target];if(r<0)continue;
   for(const residue of (r===0||2*r===p?[r]:[r,p-r])){
    let lo=residue;while(lo<2)lo+=p;
    for(let a=lo;a<=Amax;a+=p){let y=work[a],e=0;do{y/=p;e^=1;}while(y%p===0);work[a]=y;if(e){kernel[a]*=p;rare[a]=p;}}
   }
  }
  for(let a=2;a<=Amax;a++){const r=Math.floor(Math.sqrt(work[a]));if(r*r!==work[a]){kernel[a]=0;continue;}ids.push(a);const k=kernel[a];if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(a);}
  good+=ids.length;const pairs=[...buckets.values()].filter(v=>v.length>=2);
  function put(a,b,c){if(b>c)[b,c]=[c,b];hits.push([a,b,c]);}
  for(const a of ids){const d=kernel[a],p=rare[a];if(d===1){for(const others of pairs)for(let i=0;i<others.length;i++)if(others[i]>a)for(let j=i+1;j<others.length;j++)put(a,others[i],others[j]);continue;}
   const r=a%p,classes=r===0||2*r===p?[r]:[r,p-r];
   for(const rc of classes){let b=rc+Math.ceil((a+1-rc)/p)*p;for(;b<=Amax;b+=p){const d2=kernel[b];if(!d2||d2%p)continue;pairTests++;
    const g=gcd(d,d2),q1=d/g,q2=d2/g;if(q1>limitValue/q2)continue;
    const list=buckets.get(q1*q2);if(list)for(const c of list)if(c>a&&c!==b)put(a,b,c);
   }}
  }
  outputs+=hits.length;if(hits.length)allMarks.push([x,hits]);
 }
 return {Amax,xFirst,xLast,good,outputs,pairTests,allMarks};
}

export {belowSquareSearch};

export function verifyIndependent() {
  const fast = new Set();
  for (const [x, triples] of belowSquareSearch(28, 2, 160).allMarks)
    for (const triple of triples) fast.add([x, ...triple].join('/'));
  const direct = new Set();
  let tests = 0;
  for (let x = 2; x <= 160; ++x) {
    for (let a = 2; a <= 28; ++a) for (let b = a + 1; b <= 28; ++b) {
      for (let c = b + 1; c <= 28; ++c) {
        const v = [a, b, c].reduce((p, k) => p * (1 + x * (k*k - 1)), 1);
        if (!Number.isSafeInteger(v)) throw Error('unsafe control');
        const root = Math.floor(Math.sqrt(v));
        if (root * root === v) direct.add([x, a, b, c].join('/'));
        ++tests;
      }
    }
  }
  if (tests !== 465075 || direct.size !== 42 || fast.size !== direct.size ||
      [...direct].some(k => !fast.has(k))) throw Error('independent cube mismatch');
}

export function verifyCensus() {
  verifyIndependent();
  const hits = new Map();
  let rows = 0, marks = 0, checks = 0;
  for (let lo = 2; lo <= 16000; lo += 500) {
    const part = belowSquareSearch(3500, lo, Math.min(16000, lo + 499));
    rows += part.good; marks += part.outputs; checks += part.pairTests;
    for (const [x, triples] of part.allMarks) for (const triple of triples) {
      const k = triple.join('/');
      if (!hits.has(k)) hits.set(k, []);
      hits.get(k).push(x);
    }
  }
  const rich = [...hits].filter(([,xs]) => xs.length >= 3);
  if ([...hits.values()].filter(xs => xs.length >= 2).length !== 72 || rows !== 4506974 || marks !== 16074 || checks !== 4874736 ||
      JSON.stringify(rich) !== JSON.stringify([['3/6/878',[28,118,2753]]]))
    throw Error('full census mismatch');
  const points = [[1n,15804n],[28n,2182725n],[118n,18844245n],[2753n,2122240900n]];
  for (const [x,y] of points)
    if ((1n+8n*x)*(1n+35n*x)*(1n+770883n*x) !== y*y) throw Error('ordinate mismatch');
  return {roots:3500, maxInput:16000, rows, marks, checks, rich, independentTests:465075};
}

if (typeof process !== 'undefined' && process.argv[1] && import.meta.url === (await import('node:url')).pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(verifyCensus()));
