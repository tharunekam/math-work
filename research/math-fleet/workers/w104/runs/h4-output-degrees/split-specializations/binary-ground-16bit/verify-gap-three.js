"use strict";
function primeDivisors(n){const out=[];for(let i=2;i<=n;++i){if(i*i>n){out.push(n);break;}if(n%i===0){out.push(i);do n/=i;while(n%i===0);}}return out;}
function integerGcd(a,b){return b===0?a:integerGcd(b,a%b);}
function powerInteger(a,n,mod){let r=1n,v=BigInt(a),e=BigInt(n),m=BigInt(mod);while(e>0n){if(e&1n)r=r*v%m;v=v*v%m;e>>=1n;}return Number(r);}
function high(n){return 31-Math.clz32(n);}
function rem(a,b){const db=high(b);while(a&&high(a)>=db)a^=b<<(high(a)-db);return a;}
function gcdPoly(a,b){while(b)[a,b]=[b,rem(a,b)];return a;}
function fieldArithmetic(f,m){
 const size=2**m,mask=size-1,red=new Uint32Array(size);
 for(let i=0;i<size;++i)red[i]=((i*2)&mask)^((i>>(m-1))?(f^size):0);
 function mul(a,b){let c=0;while(a){if(a&1)c^=b;b=red[b];a>>>=1;}return c;}
 function pow(a,d){let ans=1;for(let i=high(d);i>=0;--i){ans=mul(ans,ans);if(d&(1<<i))ans=mul(ans,a);}return ans;}
 let frob=2;const roots=new Map();
 for(let t=1;t<=m;++t){frob=mul(frob,frob);roots.set(t,frob);}
 if(frob!==2 || primeDivisors(m).some(p=>gcdPoly(roots.get(m/p)^2,f)!==1))throw Error("reducible field");
 return {size,pow};
}

function checkProof(record){
 const fieldCache=new Map(), pow2=(a,n)=>powerInteger(2,a,n);
 const finite=[...record.seed_rows,...record.certificate.rows];
 for(const w of finite){
 const key=w.degree+":"+w.modulus;if(!fieldCache.has(key))fieldCache.set(key,fieldArithmetic(w.modulus,w.degree));
 const K=fieldCache.get(key),p=w.degree,g=w.g,ord=K.size-1;
 if(primeDivisors(p).length!==1||primeDivisors(p)[0]!==p)throw Error("nonprime degree");
 let d=w.d;if(w.kind){
 const x=w.index;
 if(g!==3||g%p===0||(w.kind==="upper"?x:x-g)%p===0)throw Error("constant-degree bound");
 d=(w.kind==="upper"?1+(2**g+1)*pow2(x,ord):(2**g+1)+pow2(x,ord));
 d=(d-1)%ord+1;if(d!==w.reduced_exponent)throw Error("index reduction");}
 const points=w.representatives.flatMap(x=>[x,x^1]);if(new Set(points).size!==6)throw Error("pair overlap");
 for(const x of points){if((K.pow(x,d)^K.pow(x^1,d))!==w.output)throw Error("bad derivative");
 const r=(d-2+ord)%ord+1;if(K.pow(x,r)===K.pow(x^1,r))throw Error("critical input");}
 }
 const S=record.pell.primes, squares=[];
 let nchecked=0;for(const b of record.pell.bases){
 const D=BigInt(b.d),x0=BigInt(b.x0),y0=BigInt(b.y0);if(x0*x0-D*y0*y0!==1n)throw Error("Pell base");
 for(let x=2;x<Number(x0);++x){const y=Math.floor(Math.sqrt((x*x-1)/Number(D)));if(x*x-Number(D)*y*y===1)throw Error("not fundamental");}
 let C=1n;for(const [p0,h,pc] of b.ranks){const p=BigInt(p0);let x=1n,y=0n;
 for(let i=1;i<=h;++i){[x,y]=[x*x0+D*y*y0,x*y0+y*x0];if((y%p===0n)!==(i===h))throw Error("wrong rank");}
 let q=1n;while(y%p===0n){y/=p;q*=p;}if(q.toString()!==pc)throw Error("wrong prime power");C*=q;}
 if(C.toString()!==b.candidate_bound)throw Error("wrong C");let x=1n,y=0n;
 for(let i=1;i<=b.first_exceeded;++i){[x,y]=[x*x0+D*y*y0,x*y0+y*x0];if((y>C*BigInt(i))!==(i===b.first_exceeded))throw Error("wrong stopping index");
 let t=y;for(let p of S){const q=BigInt(p);while(t%q===0n)t/=q;}if(t===1n)squares.push(x.toString());}
 ++nchecked;}
 if(nchecked!==2**S.length-1||new Set(record.pell.bases.map(b=>b.d)).size!==nchecked)throw Error("incomplete radicands");
 const rad=new Set(record.pell.bases.map(b=>b.d));for(let mask=1;mask<2**S.length;++mask){let d=1;for(let j=0;j<S.length;++j)if(mask&(1<<j))d*=S[j];if(!rad.delete(d))throw Error("missing radicand "+d);}if(rad.size)throw Error("stray radicand");
 const xs=[1,...squares.map(Number)].sort((a,b)=>a-b);const expected=new Set(xs.flatMap(x=>["upper"+x,...(x>3?["lower"+x]:[])]));
 for(const c of record.certificate.rows)if(!expected.delete(c.kind+c.index))throw Error("stray or repeated check");
 if(expected.size)throw Error("missing Pell index");
 const required=[11,13,17,19,23].flatMap(p=>[11,19].map(d=>p+":"+d));if(required.some(j=>!record.seed_rows.some(w=>w.degree+":"+w.d===j)))throw Error("missing seed prime");
 return {gap:3,radicands:nchecked,max_index:Math.max(...xs),seed_checks:record.seed_rows.length,final_checks:record.certificate.rows.length,physical_inputs:6*finite.length};
}
if(require.main===module)console.log(JSON.stringify(checkProof(require("./gap-three-data.json")),null,2));
