// Generic divisor coverage derives from brandontomlin2's Apache-2.0 contribution.
// Fixed below are the new twelve-prime search and its independent statement parser.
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


function auditTwelve(text,run,fullReplay){
 const bound=10n**21n;
 const expected=new Map(),allBlocks=[];let computed=0,nodes=0,exponents=0,joins=0,nondef=0,size=0;
 function fsRead(s){return [...s.matchAll(/\((\d+),(\d+)\)/g)].map(x=>[+x[1],+x[2]]);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),word=x=>x==='(10 ^ 21)'?Number(bound):Number(x);
 const need=(b,why)=>{if(!b)throw Error(why)};
 const num=fs=>fs.reduce((v,[p,e])=>v*BigInt(p)**BigInt(e),1n);
 const sigma=fs=>fs.reduce((v,[p,e])=>{let t=1n,y=1n;for(let j=0;j<e;j++){y*=BigInt(p);t+=y}return v*t;},1n);
 function tail(p,r){let n=1n;for(let j=0;j<r;j++)n*=BigInt(p+2*j);return n;}
 const lines=text.split('\n');let top=false;
 for(let j=0;j<lines.length;j++){
  const m=lines[j].match(/^private theorem (twelveCheck\d+|twelveRoots) : (.*) :=$/);if(!m)continue;
  const [name,ty]=m.slice(1),rhs=lines[j+1].trim();const refs=[...rhs.matchAll(/twelveCheck\d+/g)].map(z=>{const r=expected.get(z[0]);need(r,'missing earlier definition '+z[0]);return r;});
  const f=ty.match(/^(RangeClosed|NodeClosed) \(10 \^ 21\) (\[[^\]]*\]) (\d+) (?:(\(10 \^ 21\)|\d+) )?(\d+)$/);
  if(f){
    const fs=fsRead(f[2]),r=+f[5],p=+f[3],stop=f[4]?word(f[4]):null;
    const x={fs,r,p,stop,kind:f[1]};expected.set(name,x);
    if(rhs.startsWith('rangeF11_sound')){
      need(x.kind==='RangeClosed'&&r>=2&&r<=11&&sigma(fs)<2n*num(fs),'bad finite leaf');
      if(fullReplay){const row=run(fs,r,p,stop,100000);need(row.ok===true,'finite leaf failed');nodes+=row.calls;}
      allBlocks.push({prefix:fs,remaining:r,first:p,stop});computed++;
    }else if(rhs.startsWith('rangeClosed_append')){
      need(refs.length>=2&&refs.every(z=>z.kind==='RangeClosed'&&z.r===r&&same(z.fs,fs)),'invalid joined shapes');
      need(refs[0].p===p&&refs.at(-1).stop===stop&&refs.slice(1).every((z,i)=>refs[i].stop===z.p),'gap in range');joins++;
    }else if(rhs.startsWith('rangeClosed_single')){
      const e=refs[0];need(refs.length===1&&e.kind==='family'&&same(e.fs,fs)&&e.q===p&&p%2===1&&p+2===stop&&e.r+1===r&&e.p===stop,'single prime mismatch');
    }else if(rhs.startsWith('nodeClosed_of_block')){
      need(refs.length===1&&refs[0].kind==='RangeClosed'&&refs[0].r===r&&refs[0].p===p&&refs[0].stop===Number(bound)&&same(refs[0].fs,fs),'node range');
    }else if(rhs.startsWith('nodeClosed_of_size')){need(num(fs)*tail(p,r)>=bound,'bad size');size++;}
    else if(rhs.startsWith('nodeClosed_of_nondeficient')){need(r>0&&sigma(fs)>=2n*num(fs),'bad abundance');nondef++;}
    else throw Error('unexpected declaration '+name);
  }else if(name!=='twelveRoots'){
    const m=ty.match(/^∀ e, 0 < e → NodeClosed \(10 \^ 21\) \((\[[^\]]*\]) \+\+ \[\((\d+),e\)\]\) (\d+) (\d+)$/);
    need(m,'bad family');const fs=fsRead(m[1]),q=+m[2],p=+m[3],r=+m[4];
    need(refs.every((z,i)=>z.kind==='NodeClosed'&&z.p===p&&z.r===r&&same(z.fs,[...fs,[q,i+1]])),'exponent gap');
    const es=[...rhs.matchAll(/\(E := (\d+)\)/g)].map(z=>+z[1]);need(es.length===refs.length+1&&es.every((e,i)=>e===i+1),'wrong exponent binder');
    need(num(fs)*BigInt(q)**BigInt(es.at(-1))*tail(p,r)>=bound,'bad infinite exponent tail');
    expected.set(name,{kind:'family',fs,p,q,r});exponents++;
  }else{
    need(refs.length===17&&refs.every((z,i)=>z.kind==='RangeClosed'&&same(z.fs,[[3,i+1]])&&z.p===5&&z.stop===Number(bound)&&z.r===11),'root partition');
    need(3n**18n*tail(5,11)>=bound,'root infinite exponent tail');top=true;
  }
 }
 need(top,'missing entire target');return {declarations:expected.size,computed,nodes,joins,exponents,nondef,size,allBlocks};
}
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const target='Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3';
const proof=fs.readFileSync(path.join(__dirname,'proofs',target+'.lean'),'utf8');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'arithmetic.json'),'utf8'));
const rows=[];for(let e=15;e>=1;e--)for(const [first,stop] of [[5,7],[7,9],[9,13],[13,17],[17,10**21]])rows.push(runOdd([[3,e]],11,first,stop,2500000));
assert.deepEqual(rows,expected.roots);
assert.ok(rows.every(r=>r.ok));
const result=auditTwelve(proof,runOdd,true);const all=result.allBlocks;delete result.allBlocks;
assert.deepEqual(result,expected.literalSourceAudit);assert.equal(all.length,578);
console.log(JSON.stringify({rootProfiles:rows.length,rootNodes:rows.reduce((s,r)=>s+r.calls,0),...result}));
