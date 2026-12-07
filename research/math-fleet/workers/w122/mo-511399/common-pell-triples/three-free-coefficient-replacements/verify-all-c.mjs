import {readFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';

function fiveLocal(source, bound, primePowers) {
 const H=source.heights.map(BigInt), N=H.length, filters=[];
 for(const [p,e] of primePowers){
  const m=p**e,nClass=p===2?8:4,classBits=p===2?3:2,M=BigInt(m),P=BigInt(p);
  const qr=new Uint8Array(p);for(let q=1;q<p;q++)qr[(q*q)%p]=1;
  let nu=2;if(p!==2)while(qr[nu])++nu;
  function unitTag(u){return p===2?Number(u%8n)>>1:1-qr[Number(u%P)];}
  const classMask=(1<<classBits)-1,prop=Array.from({length:nClass},()=>new Uint8Array(m));
  for(let t=0;t<nClass;t++){const mul=p===2?(1+2*(t&3))*(t&4?2:1):(t&1?nu:1)*(t&2?p:1);
   for(let y=0;y<m;y++)prop[t][mul*y*y%m]=1;}
  const possible=new Uint8Array(1<<(N*classBits)),hred=H.map(h=>Number(h%M));
  for(let c=0;c<m;c++){let words=[0];for(let i=0;i<N;i++){const z=(1+hred[i]*c)%m,w=[];for(let t=0;t<nClass;t++)if(prop[t][z])
    for(const v of words)w.push(v|(t<<(classBits*i)));words=w;if(!words.length)break;}
   for(const w of words)possible[w]=1;}
  const tags=new Uint32Array(bound+1);
  for(let i=0;i<N;i++)for(let a=1;a<=bound;a++){let z=1n+H[i]*BigInt(a),v=0;while(z%P===0n){z/=P;v^=1;}
    tags[a]|=(unitTag(z)|(v<<(classBits-1)))<<(classBits*i);}
  filters.push({p,e,possible,tags,size:possible.reduce((s,n)=>s+n,0)/possible.length});
 }
 for(const f of filters){let good=0;let u=8107;for(let k=0;k<2048;k++){u=(1664525*u+1013904223)>>>0;let a=1+u%bound;u=(1664525*u+1013904223)>>>0;let b=1+u%bound;good+=f.possible[f.tags[a]^f.tags[b]];}f.trial=good;}filters.sort((a,b)=>a.trial-b.trial);
 const first=filters.shift(), buckets=new Map,allowed=new Map;
 for(let b=1;b<=bound;b++){let z=first.tags[b];if(!buckets.has(z))buckets.set(z,[]);buckets.get(z).push(b);}
 for(const z of buckets.keys())allowed.set(z,[...buckets].filter(([g])=>first.possible[z^g]).map(t=>t[1]));
 const pairs=[];for(let a=1;a<=bound;a++)for(const set of allowed.get(first.tags[a]))for(const b of set){if(b<=a)continue;
  let good=true;for(const f of filters)if(!f.possible[f.tags[a]^f.tags[b]]){good=false;break;}
  if(good)pairs.push([a,b]);
 }
 return {source:source.abc,bound,pairs,order:filters.map(f=>f.p**f.e)};
}


function jacobiScreen(hs,a,b){
 const h=hs.map(BigInt),N=h.map(t=>[1n+BigInt(a)*t,1n+BigInt(b)*t]);
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 function jacobi(a,n){a=(a%n+n)%n;let t=1;while(a){while(!(a&1n)){a>>=1n;const r=n&7n;if(r===3n||r===5n)t=-t;}[a,n]=[n,a];if((a&3n)===3n&&(n&3n)===3n)t=-t;a%=n;}return n===1n?t:0;}
 for(let i=0;i<h.length;i++)for(let j=0;j<h.length;j++)if(i!==j){const A=h[i]*(h[i]-h[j])*N[j][0]*N[j][1],excluded=2n*BigInt(b-a)*A;for(let k=0;k<2;k++){let den=N[i][k],g;while((g=gcd(excluded,den))>1n)den/=g;if(den>1n&&jacobi(A,den)===-1)return [i,j,k,String(den)];}}
 return null;
}


function columnFactorEngine(){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function pow(a,b,n){let s=1n;for(a%=n;b;b>>=1n){if(b&1n)s=s*a%n;a=a*a%n;}return s;}
 const small=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n],memo=new Map(small.map(p=>[p,[p]]));memo.set(1n,[]);
 function probable(n){for(const p of small)if(n%p===0n)return p===n;let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}for(let a of small){if(a>=n)break;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let j=1;for(;j<s;j++){x=x*x%n;if(x===n-1n)break;}if(j===s)return false;}return true;}
 function split(n){for(const p of small)if(n%p===0n)return p;for(let c=1n;;c++){let x=2n,y=2n,d=1n;const f=z=>(z*z+c)%n;while(d===1n){x=f(x);y=f(f(y));d=gcd(x-y,n);}if(d<n)return d;}}
 function factor(n){if(memo.has(n))return memo.get(n);let ans;
 if(probable(n)){const L=[...new Set(factor(n-1n))];let ok=L.every(q=>{for(let a=2n;a<512n&&a<n;a++)if(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/q,n)-1n,n)===1n)return true;return false;});if(!ok)throw Error('no elementary primality certificate '+n);ans=[n];}
 else{let p=split(n);ans=[...factor(p),...factor(n/p)].sort((a,b)=>a<b?-1:a>b?1:0);}
 if(ans.reduce((s,a)=>s*a,1n)!==n)throw Error('factor product');memo.set(n,ans);return ans;}
 function sf(n){let out=1n,L=factor(n);for(let i=0;i<L.length;){let j=i+1;while(j<L.length&&L[j]===L[i])j++;if((j-i)&1)out*=L[i];i=j;}return out;}
 return {sf,gcd,factor};
}

function badPrimeClosure(sources,locals){
 const E=columnFactorEngine(), pow=(a,b,n)=>{let u=1n;for(a=(a%n+n)%n;b;b>>=1n){if(b&1n)u=u*a%n;a=a*a%n;}return u;},res=(a,n)=>(a%n+n)%n;
 function qr(a,p){a=res(a,p);return a===0n||p===2n||pow(a,(p-1n)/2n,p)===1n;}
 function ok(h,d,a,b){
 const primes=new Set;
 for(let i=0;i<h.length;i++)for(const c of [a,b])for(const p of E.factor(1n+BigInt(c)*h[i]))if(d[i]%p===0n&&p>2n)primes.add(p);
 for(const p of primes){
 const i=d.findIndex(q=>q%p===0n), base=res(-pow(h[i],p-2n,p),p), req=[];let fixed=null;
 for(let j=0;j<h.length;j++){
 const u=1n+h[j]*base;
 if(d[j]%p===0n){if(u%p)return false;req.push([u/p,h[j],d[j]/p]);}
 else if(u%p===0n){const z=res(-(u/p)*pow(h[j],p-2n,p),p);if(fixed!==null&&z!==fixed)return false;fixed=z;}
 else if(!qr(u*d[j],p))return false;
 }
 function lift(z){return req.every(([u,h,d])=>qr((u+h*z)*d,p));}
 if(fixed!==null&&!lift(fixed))return false;
 if(fixed===null&&req.length>1&&p<=1000n){let z=0n;while(z<p&&!lift(z))z++;if(z===p)return false;}
 }return true;
 }
 return locals.map(s=>({source:s.source,fields:s.fields.map(f=>{const h=f.heights.map(BigInt),rows=f.surv.filter(([a,b,D])=>ok(h,D.map(BigInt),a,b));return {heights:f.heights,screened:f.surv.length,rows};})}));
}

function localSearch(sources, M, moduli) {
  const engine=columnFactorEngine(), answers=[];
  for (const source of sources) {
    const {pairs}=fiveLocal(source,M,moduli);
    const left=pairs.filter(([a,b])=>!jacobiScreen(source.heights,a,b));
    const ds=left.map(([a,b])=>[a,b,source.heights.map(s=>{
      const h=BigInt(s),u=engine.sf(1n+BigInt(a)*h),v=engine.sf(1n+BigInt(b)*h),g=engine.gcd(u,v);
      return String((u/g)*(v/g));
    })]);
    const row=badPrimeClosure(null,[{source:source.abc,fields:[{heights:source.heights,surv:ds}]}])[0].fields[0];
    answers.push({source:source.abc,small:pairs.length,jacobi:left.length,remaining:row.rows});
  }
  return answers;
}

function proveSpecial(row,sources,firstSieve,balancedOrbits) {
  if(row.perm==='split') {
    if(row.a!==5||row.b!==3480||row.ds[0]!=='6'||row.ds[2]!=='1')throw Error('split mismatch');
    return {method:'difference-of-squares',c:5,admissible:false};
  }
  const E=columnFactorEngine(), squarefreeProduct=(u,v)=>{const g=E.gcd(u,v);return (u/g)*(v/g);};
  const I=[...row.perm].map(Number),X=I.map(i=>Number(sources[row.source].heights[i])),ds=I.map(i=>row.ds[i]);
  if(X.some(x=>!Number.isSafeInteger(x)))throw Error('large numeric field');
  const s=X.map((h,i)=>squarefreeProduct(E.sf(BigInt(h)),BigInt(ds[i])));
  const D=[[0,1],[0,2],[1,2]].map(([i,j])=>String(squarefreeProduct(s[i],s[j])));
  const [p,h,n]=row.params??(row.short?[2000,256,50000]:[4500,310,100000]);
  const r=firstSieve({X,ds,D,per:[0,1,1]},p,h,n,balancedOrbits,false);
  if(r.status!=='closed'||r.solutions.length||r.indices.length||
      [r.at,r.orbits,r.work].join('/')!==row.terminal.join('/'))throw Error('terminal mismatch '+[row.a,row.b]);
  return r;
}

function verifyAll(data, graph, firstSieve, balancedOrbits) {
  const {sources,moduli,terminal}=data,cases=localSearch(sources,5000,moduli);
  const expected=new Set(terminal.map(q=>[q.source,q.a,q.b].join('/'))), actual=new Set;
  let graphPairs=0,accepted=0;
  for(const [i,s] of cases.entries())for(const [a,b,d] of s.remaining) {
    if(s.source.includes(a)&&s.source.includes(b)) {
      const matches=graph.rows.filter(r=>r.target.abc.join('/')===s.source.join('/')&&r.target.pair.join('/')===[a,b].join('/'));
      if(matches.length!==10)throw Error('incomplete source-pair graph');
      const actualCoefficients=matches.map(r=>{const g=BigInt(r.target.g);return r.proof.solutions.map(BigInt).filter(n=>n%g===0n).map(n=>String(n/g));});
      const solutions=actualCoefficients[0].filter(c=>BigInt(c)>BigInt(b)&&actualCoefficients.every(set=>set.includes(c)));
      const trueC=a===s.source[0]&&b===s.source[1]?[String(s.source[2])]:[];
      if(solutions.join('/')!==trueC.join('/'))throw Error('wrong original intersection');
      graphPairs++;accepted+=solutions.length;
    } else {
      const row=terminal.find(r=>r.source===i&&r.a===a&&r.b===b);
      if(!row||row.ds.join('/')!==d.join('/'))throw Error('unexpected survivor');
      actual.add([i,a,b].join('/'));
    }
  }
  if(graphPairs!==23||accepted!==11||actual.size!==expected.size||[...actual].some(k=>!expected.has(k)))throw Error('scope mismatch');
  const out=terminal.map(r=>proveSpecial(r,sources,firstSieve,balancedOrbits));
  const work=out.reduce((sum,r)=>sum+(r.work||0),0);
  if(work!==326||out.filter(r=>r.status==='closed').length!==35)throw Error('norm totals');
  return {sourcePairs:graphPairs,sourceModels:accepted,configurations:12*5000*4999/2,normSystems:35,split:1,work};
}

export {localSearch,proveSpecial,verifyAll};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const read=path=>JSON.parse(readFileSync(fileURLToPath(new URL(path,import.meta.url)),'utf8'));
 console.log(JSON.stringify(verifyAll(read('./all-c-cases.json'),read('../five-mark-coefficient-replacements/certificates.json'),firstSieve,balancedOrbits)));
}
