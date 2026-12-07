// Apache-2.0. The credited generic search is described in ValuationOne.md.
function runOdd(prefix,remaining,first,stop,limit=2000000,K=8192) {
  const B=10n**21n, sat=(x,y)=>x>y?x-y:0n;
  const sieve=new Uint8Array(65536); for(let i=2;i*i<sieve.length;i++) if(!sieve[i]) for(let j=i*i;j<sieve.length;j+=i)sieve[j]=1;
  const typeCache=new Map(), defectCache=new Map();
  function types(r,t){const key=r*10+t;if(typeCache.has(key))return typeCache.get(key);
    const M=32, mask=M-1, pairs0=[],pairs1=new Set();
    for(let q=1;q<M;q+=2){pairs0.push([q,(q+1)&mask]);let val=q,sum=(1+q)&mask;
      for(let e=2;e<=M+1;e++){val=(val*q)&mask;sum=(sum+val)&mask;pairs1.add(val*M+sum)}}
    let layer=new Int8Array(M*M);layer.fill(100);layer[M+1]=0;
    const pairsPlus=[...pairs1].map(v=>[Math.floor(v/M),v%M]);
    for(let i=0;i<r;i++){const next=new Int8Array(M*M);next.fill(100);for(let v=0;v<M*M;v++){
      const cost=layer[v];if(cost>t)continue;const yy=Math.floor(v/M),ss=v%M;
      for(const [y,h] of pairs0){const j=((yy*y)&mask)*M+((ss*h)&mask);if(cost<next[j])next[j]=cost}
      if(cost<t)for(const [y,h] of pairsPlus){const j=((yy*y)&mask)*M+((ss*h)&mask);if(cost+1<next[j])next[j]=cost+1}
    }layer=next}const out=[];for(let j=0;j<layer.length;j++)if(layer[j]<=t)out.push([Math.floor(j/M),j%M]);typeCache.set(key,out);return out;
  }
  function allowedDefects(r,t,u,s){const key=((r*10+t)*32+u)*32+s;if(defectCache.has(key))return defectCache.get(key);
    const a=new Uint8Array(32*32);for(const [y,h]of types(r,t))a[y*32+((s*h-2*u*y)&31)]=1;defectCache.set(key,a);return a;
  }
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
    const minimum=times(P,r)[0];let repeated=0, excessFactor=1n;
    while(repeated<r && u*minimum*excessFactor*P<B){excessFactor*=P;repeated++}
    const divisor=s*(1n<<BigInt(r-repeated));
    const g=gcd(2n*u,divisor),needed=ns.filter(x=>x%g===0n);if(!needed.length)return true;const a=divisor/g, inv=inverse(2n*u/g%a,a);const low=times(P,r)[0], W=210n;
    const M=32;
    const allowed=allowedDefects(r,repeated,0,1);
    function blocked(x){let q=(a-(x/g)%a)*inv%a;if(q<low)q+=((low-q+a-1n)/a)*a;
      if(u*q>=B)return true;
      let yy=Number(q%32n), ss=Number(((2n*u*q+x)/s)%32n), dy=Number(a%32n), ds=Number((2n*u*a/s)%32n), possible=false;
      for(let m=0;m<32;m++,yy=(yy+dy)&31,ss=(ss+ds)&31)if(allowed[yy*32+ss]){possible=true;break}
      if(!possible)return true;
      for(let k=0;k<210;k++,q+=a){if(u*q>=B)return true;
        const sigY=(2n*u*q+x)/s;
        if((q%3n!==2n || sigY%3n===0n) && allowed[Number(q%32n)*32+Number(sigY%32n)]&&q%2n===1n&&gcd(q,u)===1n&&[3n,5n,7n].every(v=>P<=v||q%v!==0n))return false;
      }
      return gcd(a,W)>1n && [2n,3n,5n,7n].some(v=>(v===2n||P>v)&&a%v===0n&&q%v===0n);
    }
    return needed.every(blocked);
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
if(process.argv.includes('--all')) {
  const fs=require('node:fs');
  const path=require('node:path');
  const assert=require('node:assert/strict');
  const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,'all-ten-residue-orders.json'),'utf8'));
  for (const row of receipt.rows) assert.deepEqual(runOdd(row.prefix,9,row.first,row.stop,4000000),row);
  console.log(JSON.stringify(receipt.totals));
} else {
const cuts=[[5,7,615384],[7,9,157354],[9,15,5181],[15,10**21,1]];
for(const [lo,hi,nodes] of cuts){
  const result=runOdd([[3,1]],9,lo,hi,4000000);
  if(!result.ok || result.calls!==nodes)throw Error(JSON.stringify(result));
  console.log(JSON.stringify(result));
}
}
