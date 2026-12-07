// Numerical predictor for the generic Apache-2.0 divisor-coverage checker by brandontomlin2.
// Original fork git SHA 994f22da26ff8949fd8ab884a9defdceecd88a3e. New target has v_3(n)=1.
function runOdd(prefix,remaining,first,stop,limit=2000000,K=8192) {
  const B=10n**21n, sat=(x,y)=>x>y?x-y:0n;
  const sieve=new Uint8Array(65536); for(let i=2;i*i<sieve.length;i++) if(!sieve[i]) for(let j=i*i;j<sieve.length;j+=i)sieve[j]=1;
  let calls=0, leaves=0, reused=0, residue=0, firstBad=null;
  function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
  function inverse(a,m){let s=1n,t=0n,b=m;while(b){const q=a/b;[a,b]=[b,a%b];[s,t]=[t,s-q*t]}return (s%m+m)%m}
  function cover(fs,u,s){const T=s-u;let ds=[1n];for(const [q,e] of fs){let init=ds.slice(),p=1n;for(let i=0;i<e;i++){p*=q;for(const a of init)ds.push(a*p)}}ds.sort((a,b)=>a<b?-1:a>b?1:0);
    let W=0n, bits=1n, i=0;while(i<ds.length&&ds[i]<u&&W+ds[i]<=K){W+=ds[i];bits|=bits<<ds[i];i++}const mask=(1n<<(W/2n+1n))-1n,miss=mask&~bits;let C=miss?BigInt(miss.toString(2).length):0n;if(C===0n||2n*C>T||C>u||2n*C>W)return null;
    let hi=W-C;while(hi<T/2n&&i<ds.length&&ds[i]<u&&C+ds[i]<=hi+1n){hi+=ds[i++]}
    if(hi<T/2n)return null;let G=1n,fold=bits;while(G<=64n){const m=(1n<<(sat(C+1n,G)))-1n;if((fold&m)===m)break;fold|=bits>>G;G++}
    const checkedWindowMask=(1n<<sat(C+1n,G))-1n;if((fold&checkedWindowMask)!==checkedWindowMask)return null;
    const centralMask=(1n<<(W-2n*C+1n))-1n;if(((bits>>C)&centralMask)!==centralMask)return null;
    let ns=[];for(let j=1n;j<C;j++)if(!((bits>>j)&1n))ns.push(j);return {C,G,ns};
  }
  function xs(u,s,P,r,c){const {C,G,ns}=c,T=s-u;if(u+2n*C>(P+1n)*T+1n)return false;let b=u,t=T,p=P;for(let k=r;k>=1;k--){if(b*(1n+sat(t+1n,2n*C)/G)**BigInt(k)<B)return false;b*=p;t*=p;p+=2n}
    const g=gcd(2n*u,s),needed=ns.filter(x=>x%g===0n);if(!needed.length)return true;const a=s/g, inv=inverse(2n*u/g%a,a);return needed.every(x=>u*((a-(x/g)%a)*inv%a)>=B);
  }
  function x1(u,s,P,c){const {C,G,ns}=c,d=2n*u-s,T=s-u,k=s/d,rho=s%d,qa=(2n*u-1n)/d,qb=(B-1n)/u;if((qa<qb?qa:qb)*G+2n*C>T+1n||u+2n*C>(P+1n)*T+1n)return false;
    for(const e of ns)if(e>=rho&&(e-rho)%d===0n&&k>=(e-rho)/d){const q=k-(e-rho)/d;if(q>=P&&q*u<B)return false}
    if(!rho||k+2n<=P)return true;const q=k+1n;let pw=q*q,sg=1n+q+pw;for(;u*pw<B;){if(ns.includes(sat(s*sg,2n*u*pw)))return false;pw*=q;sg+=pw}return true;
  }
  function times(P,r){let n=1n,d=1n;for(let i=0;i<r;i++,P+=2n){n*=P;d*=P-1n}return [n,d]}
  function rec(fs,u,s,r,P,c,cap=null){if(++calls>limit)throw Error('budget');if(s>=2n*u)return true;
    if(r===1){leaves++;if(s*P<=2n*u*(P-1n))return true;c=c||cover(fs,u,s);if(c&&(x1(u,s,P,c)||xs(u,s,P,1,c)))return true;firstBad=fs.map(([q,e])=>[Number(q),e]);return false}
    const lo=2n*((1n+s/(2n*u-s))/2n)+1n;if(P<lo)P=lo;let [tm,td]=times(P,r);if(u*tm>=B||s*tm<=2n*u*td)return true;if(!c)c=cover(fs,u,s);else reused++;if(!cap&&c&&xs(u,s,P,r,c)){residue++;return true}
    for(let q=P;q<(cap||B);q+=2n){if(q<65536n&&sieve[Number(q)])continue;const q2=q+2n;[tm,td]=times(q2,r-1);if(u*q*tm>=B||s*q*tm<=2n*u*(q-1n)*td)return true;
       const childCtx=c&&q*c.G+2n*c.C<=s-u+1n&&u+2n*c.C<=(q+1n)*(s-u)+1n?c:null;
       let v=u*q,sg=s*(q+1n);for(let e=1;v*tm<B;e++,v*=q,sg=sg*q+s){if(!rec([...fs,[q,e]],v,sg,r-1,q2,childCtx))return false}
    }return true;
  }
  let u=1n,s=1n;const fs=prefix.map(([q,e])=>[BigInt(q),e]);for(const [q,e] of fs){u*=q**BigInt(e);s*=(q**BigInt(e+1)-1n)/(q-1n)}
  let ok;try{ok=rec(fs,u,s,remaining,BigInt(first),null,stop?BigInt(stop):null)}catch(e){if(e.message!=='budget')throw e;ok=null}return {prefix,remaining,first,stop,ok,firstBad,calls,leaves,reused,residue}
}

const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const B=10n**21n, bounds=[5,7,9,13,17,Number(B)],primes=[5,7,11,13,17,19,23,29];
for(const k of [7,8,9]){
 const data=JSON.parse(fs.readFileSync(path.join(__dirname,'support-'+k+'.json'),'utf8')),by=new Map(),report=data.report;
 const key=(p,q,l,h)=>JSON.stringify([p,q,l,h]);
 let nodes=0,terminal=0;
 for(const {K,row} of data.rows){
  const z=runOdd(row.prefix,row.remaining,row.first,row.stop,16000000,K);
  assert.deepEqual(z,row);assert.equal(z.ok,true);
  const key0=key(row.prefix,row.remaining,row.first,row.stop);assert.ok(!by.has(key0));by.set(key0,row);
  nodes+=z.calls;terminal+=z.leaves;
 }
 const max=report.maximumV3,product=primes.slice(0,k-1).reduce((s,p)=>s*BigInt(p),1n);
 assert.ok(3n**BigInt(max)*product<B&&3n**BigInt(max+1)*product>=B);
 for(let e=1;e<=max;e++)for(let m=0;m<bounds.length-1;m++){
  const p=bounds[m],right=bounds[m+1];if(by.delete(key([[3,e]],k-1,p,right)))continue;
  assert.equal(right,p+2);let t=1n;for(let j=0;j<k-2;j++)t*=BigInt(p+2+2*j);
  for(let a=1;3n**BigInt(e)*BigInt(p)**BigInt(a)*t<B;a++)assert.ok(by.delete(key([[3,e],[p,a]],k-2,p+2,Number(B))));
 }
 assert.equal(by.size,0);assert.equal(data.rows.length,report.positiveRows);assert.equal(nodes,report.recursiveNodes);assert.equal(terminal,report.terminalTests);
 console.log(JSON.stringify({k,rows:data.rows.length,nodes,terminal}));
}
