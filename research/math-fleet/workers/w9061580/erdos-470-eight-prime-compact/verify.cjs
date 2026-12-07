'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const crypto=require('node:crypto');
// Numerical predictor for the generic Apache-2.0 divisor-coverage checker by brandontomlin2.
// Original fork git SHA 994f22da26ff8949fd8ab884a9defdceecd88a3e. The eight-prime target allows every positive valuation at 3.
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
// The last endpoint is 10^21, exactly representable here and converted to BigInt before testing.

function auditEight(src,run){
 const bound=1e21,B=10n**21n, mapP=new Map(),groups=new Map(),tables=new Map(), proven=new Map(), seen=new Set(), used=new Set(), usedRoots=new Set();let nodes=0,maxLeaf=0,maxGroup=0,joins=0,prime=0,refs=0,nondef=0;
 function insist(v,m){if(!v)throw Error(m)}function num(x){if(x==='CaseBound')return bound;insist(/^\d+$/.test(x),'bad natural '+x);return Number(x)}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b)}function key(a){return JSON.stringify(a)}
 function size(fs){return fs.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n)}function cutoff(fs,p,r){let v=size(fs);for(let i=0;i<r;i++)v*=BigInt(p+2+2*i);let e=0;while(v<B){v*=BigInt(p);e++}return Math.max(1,e)}
 for(const m of src.matchAll(/^abbrev (P\d+) : Factors := \[([^\n]*)\]$/gm)){const fs=Array.from(m[2].matchAll(/\((\d+),(\d+)\)/g),p=>[+p[1],+p[2]]);insist(fs.length&&fs.map(x=>'('+x.join(',')+')').join(',')===m[2],'bad prefix');mapP.set(m[1],fs)}
 for(const m of src.matchAll(/^private abbrev (T\d+) : List Block := \[([^\n]*)\]$/gm)){const blocks=[];for(const a of m[2].matchAll(/\((\d+),(P\d+),(\d+),(\d+|CaseBound)\)/g)){insist(mapP.has(a[2]),'Unknown prefix');blocks.push([mapP.get(a[2]),+a[3],num(a[4]),+a[1]])}insist(blocks.length===m[2].split('),(').length,'block count');tables.set(m[1],blocks)}
 for(const m of src.matchAll(/^private theorem (G\d+) : BlocksClosed CaseBound (T\d+) := blocksF9_sound \(K := (\d+)\) \(lg := 16\) \(by decide \+kernel\)$/gm)){const t=tables.get(m[2]);insist(t&&[8192,16384,32768].includes(+m[3]),'range table');let sum=0;for(const [fs,p,z,r]of t){insist(r>=2&&r<=9&&p%2===1&&z>p,'input');if(run){const v=run(fs,r,p,z,16000,+m[3]);insist(v.ok===true,'failed arithmetic '+key([fs,r,p,z,m[3]]));sum+=v.calls;maxLeaf=Math.max(v.calls,maxLeaf)}}insist(sum<=16000,'group budget');maxGroup=Math.max(sum,maxGroup);nodes+=sum;groups.set(m[1],t)}insist(groups.size===tables.size,'missing group proof');
 function lex(s){const ts=s.match(/:=|\+kernel|[A-Za-z_][A-Za-z_\d]*|\d+|[^\s]/g)||[];let i=0;return {get:()=>ts[i++],peek:()=>ts[i],eat(t){insist(ts[i++]===t,'expected '+t+' near '+ts.slice(i-4,i+6).join(' '))},done:()=>i===ts.length}}
 function arg(t,k,w){t.eat('(');t.eat(k);t.eat(':=');const v=t.get();insist(v===String(w),'expected argument '+k+'='+w+' got '+v);t.eat(')')}
 function decide(t,k){t.eat('(');t.eat('by');t.eat('decide');if(k)t.eat('+kernel');t.eat(')')}
 function rng(t,S){const [fs,p,z,r]=S;const op=t.get();if(op==='useBlock'){const g=t.get(),i=num(t.get()),q=groups.get(g)?.[i];insist(q&&eq(q,S),'block projection '+key([q,S]));const sig=g+':'+i;insist(!seen.has(sig),'reused block '+sig);seen.add(sig);refs++;return}
 if(/^R\d+$/.test(op)){insist(eq(proven.get(op),S),'wrong row reference '+op);used.add(op);return}
 if(op==='fullAbundant'){decide(t,false);decide(t,true);const v=fs.reduce((a,[p,e])=>a*((BigInt(p)**BigInt(e+1)-1n)/(BigInt(p)-1n)),1n);insist(r>0&&2n*size(fs)<=v,'nondef');nondef++;return}
 if(op==='joinRanges'){const m=num(t.get());insist(p<m&&m<z,'split bounds');t.eat('(');rng(t,[fs,p,m,r]);t.eat(')');t.eat('(');rng(t,[fs,m,z,r]);t.eat(')');joins++;return}
 insist(op==='primeRange'&&p%2===1&&z===p+2&&r>=3,'singleton '+op);decide(t,false);t.eat('(');let e=1;for(;t.peek()==='countExponent';e++){t.eat('countExponent');t.eat('(');rng(t,[[...fs,[p,e]],p+2,bound,r-1]);t.eat(')');t.eat('(')}const end=cutoff(fs,p,r-1);insist(e===end,'exponent coverage '+key([S,e,end]));t.eat('endExponents');t.eat('(');t.eat('fs');t.eat(':=');insist(eq(mapP.get(t.get()),fs),'exponent prefix');t.eat(')');arg(t,'q',p);arg(t,'E',e);arg(t,'P',p+2);arg(t,'r',r-1);decide(t,false);decide(t,true);for(let i=0;i<e;i++)t.eat(')');prime++}
 for(const m of src.matchAll(/^private theorem ([RE]\d+) : CaseRange (P\d+) (\d+) (\d+|CaseBound) (\d+) :=\n  ([^\n]+)$/gm)){const S=[mapP.get(m[2]),+m[3],num(m[4]),+m[5]],ts=lex(m[6]);rng(ts,S);insist(ts.done(),'unexpected remainder '+m[1]);proven.set(m[1],S)}
 const full=src.match(/^private theorem eightRoots : ∀ e, 0 < e → CaseRange \[\(3,e\)\] 5 CaseBound 7 :=\n  ([^\n]+)$/m);insist(full,'root type');const ts=lex(full[1]);for(let e=1;e<=30;e++){ts.eat(e===30?'rangeClosed_exp_of_size':'rangeClosed_exp_cons');ts.eat('(');ts.eat('fs');ts.eat(':=');ts.eat('[');ts.eat(']');ts.eat(')');arg(ts,'p',3);arg(ts,'E',e);arg(ts,'P',5);arg(ts,'stop','CaseBound');arg(ts,'r',7);if(e<30){const name=ts.get();insist(eq(proven.get(name),[[[3,e]],5,bound,7]),'outer root '+e);usedRoots.add(name);ts.eat('(')}else{decide(ts,false);decide(ts,true);insist(cutoff([],3,7)===e,'infinite root cutoff')}}for(let i=0;i<29;i++)ts.eat(')');insist(ts.done(),'root tail');
 insist(seen.size===[...groups.values()].reduce((s,x)=>s+x.length,0),'unused numeric block');insist(used.size+usedRoots.size===proven.size,'unused row or exponent');insist(src.includes('card = 8)')&&src.includes('theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H3 := by'),'target type');return {leaves:refs,groups:groups.size,used_rows:used.size,exponents:usedRoots.size,interval_joins:joins,fixed_prime_splits:prime,nondeficient:nondef,checked_nodes:nodes,max_leaf_nodes:maxLeaf,max_group_nodes:maxGroup}
}
const source=fs.readFileSync(path.join(__dirname,'proofs','Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.lean'),'utf8');
assert.equal(Buffer.byteLength(source),521397);
assert.equal(crypto.createHash('sha256').update(source).digest('hex'),'ed11ce01aab2b100b2de12610ce97371458d3bc8f4493a1c2ac2271056d24415');
const actual=auditEight(source,runOdd);
assert.deepEqual(actual,{"leaves":2039,"groups":324,"used_rows":204,"exponents":29,"interval_joins":808,"fixed_prime_splits":142,"nondeficient":39,"checked_nodes":3785434,"max_leaf_nodes":15997,"max_group_nodes":15997});
console.log(JSON.stringify(actual));
