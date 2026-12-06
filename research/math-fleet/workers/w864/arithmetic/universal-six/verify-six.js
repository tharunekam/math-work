'use strict';
function auditSix(core) {
  function gcd(a,b) {while(b) [a,b]=[b,a%b];return a;}
  function root4(n) {
    let l=0n,r=1n;
    while(r**4n<=n)r*=2n;
    while(r-l>1n) {const t=(r+l)/2n;if(t**4n<=n)l=t;else r=t;}
    return l;
  }
  function normalized(words) {return words.map(a=>a.join(',')).sort().join(';');}
  function egypt(left,n,d,lo,prior,out) {
    if(left===1n) {
      if(d%n===0n && d/n>=lo) {
        const ds=prior.concat(d/n),lcm=ds.reduce((a,b)=>a/gcd(a,b)*b,1n);
        out.push(ds.map(p=>lcm/p).sort((a,b)=>a<b?-1:a>b?1:0));
      }return;
    }
    for(let v=lo>1n+d/n?lo:1n+d/n;v<=left*d/n;v++) {
      const t=n*v-d,h=d*v,g=gcd(t,h);
      egypt(left-1n,t/g,h/g,v+1n,prior.concat(v),out);
    }
  }
  const forms=[];egypt(6n,1n,1n,2n,[],forms);
  if(normalized(forms)!==normalized(core.templates(6).map(o=>o.slopes)))throw Error('template list');
  let direct=0,maxSum=0n,globalLocal=0,square=0,overlap=0;
  const mod=core.fourthModuli(core.localModuli);
  for(const a of forms) {
    const sum=a.reduce((x,y)=>x+y,0n);if(sum>maxSum)maxSum=sum;
    if(a.some(v=>sum%v!==0n))throw Error('reciprocal identity');
    for(let t=1n;t<=128n;t++) {
      const n=a.reduce((v,f)=>v*(1n+f*t),1n)-1n;
      if(root4(n)**4n===n)throw Error('unreported small positive');
      ++direct;
    }
    const c=core.coefficients(a),A=c[0],sq=core.integerSqrt(A)**2n===A;
    const dead=core.splitFourth(Number(sum)).every(s=>core.localFourthFilter(c,s,mod));
    if(dead)globalLocal++;if(sq)square++;if(dead&&sq)overlap++;
  }
  // Construct several genuine fourth powers inside positive degree-six products.
  // First five slopes are fixed. Choose the final slope so the product equals k^4+1.
  // The special t=1 example is integral directly. Further tests at general s
  // exercise the sieved quintic J via adjusting its constant coefficient.
  const primes=[17n,41n,73n,89n,97n];
  let seed=0n,product=1n;
  for(const p of primes) {
    while((seed**4n+1n)%p)seed+=product;
    product*=p;
  }
  seed+=product;
  const fixed=primes.concat((seed**4n+1n)/product).map(v=>v-1n);
  const base=core.sixCandidates(core.coefficients(fixed),1n,25);
  if(!base.hits.some(h=>h.x===1&&h.k===String(seed)))throw Error('six-factor positive control');
  const controls=[];
  for(const [s,x] of [[1n,2n],[2n,3n],[3n,4n],[5n,7n],[6n,9n],[10n,11n]]) {
    const t=s*x**4n,c=[5n,12n,3n,8n,7n,0n];
    let f=0n;for(const v of c)f=f*t+v;
    const y=s*(1n+root4(s*f)/s);c[5]=y**4n/s-f;
    const got=core.sixCandidates(c,s,20).hits.map(h=>h.x).sort((a,b)=>a-b);
    const expected=[];
    for(let j=1n;j<=20n;j++) {
      let n=0n;for(const v of c)n=n*(s*j**4n)+v;
      n*=s;if(root4(n)**4n===n)expected.push(Number(j));
    }
    if(got.join()!==expected.join()||!got.includes(Number(x)))throw Error('positive calibration');
    controls.push({s:String(s),x:String(x),hits:got});
  }
  return {templates:forms.length,maxSum:String(maxSum),direct,smallPowers:0,globalLocal,square,overlap,union:globalLocal+square-overlap,positiveSextic:base.hits,controls};
}
if(require.main===module) {
  const fs=require('fs'),vm=require('vm');
  const source=fs.readFileSync(process.argv[2],'utf8');
  const core=vm.runInNewContext(source+'\n;({templates,coefficients,fourthModuli,localModuli,integerSqrt,splitFourth,localFourthFilter,sixCandidates})',{require:{},module:{}});
  console.log(JSON.stringify(auditSix(core),null,2));
}
