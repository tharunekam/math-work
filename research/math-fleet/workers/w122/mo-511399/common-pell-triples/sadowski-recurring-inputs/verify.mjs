import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {polynomialGram,reducedSections,sieveWords,extraPrimes} from './finite-fields.mjs';
const packet=JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
function gusic(v0){
 const v=BigInt(v0),D=8n+10n*v-v*v,F=v**4n+76n*v*v+64n,G=5n*v*v-2n*v-40n,H=v*v-4n*v-8n;
 const vals=[-1n,2n,3n,D,v-4n,v+2n,F,v,G,H,v-6n,3n*v+4n];if(vals.some(x=>!x))return null;
 const groups=[[3,4,5,6,7,8],[3,4,5,6,9,10,11],[3,7,8,9,10,11]];
 const primes=[];for(let p=5;p<=500;p+=2){let isp=true;for(let k=3;k*k<=p;k+=2)if(p%k===0)isp=false;if(isp)primes.push(p);}
 const witnesses=groups.map(group=>{const columns=[0,1,2,...group],basis=[],w=[];
  for(const p of primes){const P=BigInt(p),sq=new Set;for(let a=1;a<p;a++)sq.add(a*a%p);let mask=0,ok=true;for(const[j,i]of columns.entries()){const t=Number((vals[i]%P+P)%P);if(!t){ok=false;break;}if(!sq.has(t))mask|=1<<j;}
   if(!ok)continue;let u=mask;for(let j=0;j<columns.length;j++)if(u>>j&1){if(basis[j])u^=basis[j];else{basis[j]=u;w.push([p,mask]);break;}}if(w.length===columns.length)break;
  }return w;
 });if(witnesses.some((w,i)=>w.length!==groups[i].length+3))return null;
 const P=6n*D*(v-4n)*(v+2n)*F,Q=4n*D*v*G*G,roots=[0n,P,Q].sort((a,b)=>a<b?-1:1);
 return {v:String(v),values:vals.map(String),witnesses,roots:[roots[1]-roots[0],roots[2]-roots[0]].map(String)};
}

function splitSelmer(P,Q) {
 const p=BigInt(P),q=BigInt(Q),roots=[0n,p,q],places=new Set([2n]);
 function factor(n){const f=[];for(let k=2n;k*k<=n;k+=k===2n?1n:2n){if(n%k)continue;let e=0;while(n%k===0n){n/=k;e++;}f.push([k,e]);}if(n>1n)f.push([n,1]);return f;}
 for(const v of [p,q,q-p])for(const[k]of factor(v))places.add(k);
 const primes=[...places].sort((a,b)=>a<b?-1:1),units=[-1n,...primes],n=units.length,global=[],cert=[],tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]];
 function mod(x,m){x%=m;return x<0n?x+m:x;}
 function pow(a,k,m){a=mod(a,m);let v=1n;while(k){if(k%2n)v=v*a%m;a=a*a%m;k/=2n;}return v;}
 function push(basis,m){let u=m;while(u){const j=u.toString(2).length-1;if(!basis[j]){basis[j]=u;return true;}u^=basis[j];}return false;}
 function count(b){return b.filter(x=>x!==undefined).length;}
 for(const l of [0n,...primes]){
  const dim=l===0n?1:l===2n?3:2,max=l===0n?1:l===2n?3:2,local=[],witness=[],cache=new Map;
  function sign(x){if(!x)throw Error('zero loc');if(l===0n)return x<0n?1:0;let t=0;while(x%l===0n){x/=l;t^=1;}if(l===2n){const r=Number(mod(x,8n));return t+2*([0,0,0,3,0,2,0,1][r]);}const u=mod(x,l);let s=cache.get(u);if(s===undefined){s=pow(u,(l-1n)/2n,l)===1n?0:2;cache.set(u,s);}return t+s;}
  function insert(u,v,mark){if(push(local,BigInt(sign(u)+(sign(v)<<dim))))witness.push(mark);}
  for(let i=0;i<tors.length;i++)insert(...tors[i],['T',i]);if(l!==0n&&count(local)<max){
   search:for(let dPow=0;dPow<=2;dPow++){const d=l**BigInt(dPow);for(let e=0;e<=28;e++){const z=l**BigInt(e);for(let center=0;center<3;center++)for(let t=1;t<=50;t++)for(const s of [-1n,1n]){const x=roots[center]*d*d+s*BigInt(t)*z,ns=roots.map(r=>x-r*d*d);if(ns.some(u=>!u))continue;if((sign(ns[0])^sign(ns[1])^sign(ns[2]))!==0)continue;insert(ns[0],ns[1],[String(x),String(d)]);if(count(local)===max)break search;}}}
  }if(count(local)!==max)throw Error('local image '+l);
  const maps=units.map(sign);const ls=local.filter(x=>x!==undefined).map(Number);
  function par(x){let d=0;while(x){x&=x-1;d^=1;}return d;}
  for(let w=1;w<(1<<(2*dim));w++){if(ls.some(v=>par(w&v)))continue;let row=0n;for(let j=0;j<n;j++){if(par(w&maps[j]))row|=1n<<BigInt(j);if(par(w&(maps[j]<<dim)))row|=1n<<BigInt(j+n);}push(global,row);}
  cert.push({p:String(l),witness});
 }
 return {p:String(p),q:String(q),support:primes.map(String),constraints:count(global),rankUpper:2*n-count(global)-2,localWitnesses:cert};
}

function kummerWitness(p,q,gs){const pairs=[[p*q,-p],[p,p*(p-q)],...gs.map(([x,,z])=>[x,x-p*z*z])];const basis=[],ww=[];for(let l=5;l<8000&&ww.length<pairs.length;l+=2){let prime=true;for(let k=3;k*k<=l;k+=2)if(l%k===0)prime=false;if(!prime)continue;const sq=new Set;for(let i=1;i<l;i++)sq.add(i*i%l);for(let j=0;j<2;j++){let v=0,valid=true;for(const[i,uv]of pairs.entries()){const n=Number((uv[j]%BigInt(l)+BigInt(l))%BigInt(l));if(!n){valid=false;break;}if(!sq.has(n))v|=1<<i;}if(!valid)continue;const orig=v;for(let k=0;k<pairs.length;k++)if(v>>k&1){if(basis[k])v^=basis[k];else{basis[k]=v;ww.push([l,j,orig]);break;}}}}return ww;}

const terminal=[];
for(let u=1;u<=23;u++)for(let a=1;a<=130;a++)
  if(a*a-33*u*u===-32&&23*a<=132*u)terminal.push([a,u]);
assert.deepEqual(terminal,[[1,1],[10,2],[34,6],[109,19]]);
for(let j=-14;j<=14;j++){
 const v=BigInt(j),D=8n+10n*v-v*v,N=v*v-6n*v-8n,U=2n*(v*v+8n);
 const a=43n*v+32n,b=4n*v+3n,D2=8n*b*b+10n*a*b-a*a;
 assert.equal(D2,D);
 assert.equal(a*a-6n*a*b-8n*b*b,1057n*N+184n*U+736n*D);
 assert.equal(2n*(a*a+8n*b*b),6072n*N+1057n*U+4232n*D);
 const t=v,bb=12n*t+7n,cc=12n*t*t+19n*t+8n;
 const x=(16n*t*t+20n*t+5n)*(144n*t**3n+276n*t*t+157n*t+24n);
 const y=[9889,176020,1338643,5713072,15111376,25773376,28445952,19657728,7741440,1327104].reduceRight((s,k)=>s*t+BigInt(k),0n);
 assert.equal((1n+x)*(1n+bb*x)*(1n+cc*x),y*y);
}

const raw=polynomialGram(101,4);
assert.deepEqual(raw,packet.gram);
const diagonal=Array(3),M=Array.from({length:3},()=>Array(3));
for(const[i,j,steps]of raw.raw)if(i===j)diagonal[i]=[3*steps.at(-1)-92,3*steps.at(-1)+30];
for(const[i,j,steps]of raw.raw) {
  M[i][j]=M[j][i]=i===j?diagonal[i].map(x=>2*x):
    [3*steps.at(-1)-92-diagonal[i][1]-diagonal[j][1],3*steps.at(-1)+30-diagonal[i][0]-diagonal[j][0]];
}
const rowLo=M.map((r,i)=>r[i][0]-r.reduce((n,a,j)=>i===j?n:n+Math.max(Math.abs(a[0]),Math.abs(a[1])),0));
assert.deepEqual({den:3072,matrix:M,rowLo},packet.bounds);
assert.ok(2*28**2*Math.min(...rowLo)>133*3072);
const bound=27,canonical=w=>(w[0]||w[1]||w[2])>=0;
const sieve=sieveWords(bound,packet.firstPrimeSieve.stages.map(row=>row.p));
assert.deepEqual(sieve,packet.firstPrimeSieve);
const near=sieve.words.filter(w=>canonical(w)&&w.slice(0,3).every(c=>Math.abs(c)<=3));
const far=sieve.words.filter(w=>canonical(w)&&w.slice(0,3).some(c=>Math.abs(c)>3));
assert.deepEqual(extraPrimes(far,[131,149,151,163,173,251],27),packet.extraPrimeSieve);
const polynomial=reducedSections(101,near);
assert.deepEqual(polynomial,packet.remainingPrime101);
assert.equal(polynomial.filter(x=>x.integral).length,7);

const tw=packet.twist,v=BigInt(tw.parameter),D=8n+10n*v-v*v,F=v**4n+76n*v*v+64n,G=5n*v*v-2n*v-40n;
const U=12n*(v-4n)*(v+2n)*F,V=8n*v*G*G;
const roots=[0n,U,V].sort((a,b)=>a<b?-1:1);
assert.deepEqual(roots.slice(1).map(x=>String(x-roots[0])),tw.roots);
assert.deepEqual(gusic(tw.parameter),tw.gusic);
const descent=splitSelmer(...tw.roots.map(BigInt)),saved={...tw.selmer};
delete saved.globalBasis;
assert.deepEqual(descent,saved);
assert.equal(descent.rankUpper,0);
for(const[l,count]of tw.primes) {
  const p=Number(BigInt(tw.roots[0])%BigInt(l)),q=Number(BigInt(tw.roots[1])%BigInt(l));
  let total=1;
  for(let x=0;x<l;x++)for(let y=0;y<l;y++)if(((x*(x-p)*(x-q)-y*y)%l+l)%l===0)total++;
  assert.equal(total,count);
}
const pf=packet.positiveFiber,[a,b,c]=pf.abc.map(BigInt),p=c*(b-a),q=b*(c-a);
const gs=[0n,BigInt(pf.marks[1]),BigInt(pf.marks[2])].map(x=>[b*c*(1n+a*x),0n,1n]);
assert.deepEqual(kummerWitness(p,q,gs),pf.even);
assert.equal(pf.even.length,5);
console.log(JSON.stringify({signedWords:4*55**3,firstSurvivors:sieve.words.length,smallUpToSign:near.length,integralAbscissae:7,positiveRecurringAbscissae:5,twistRank:0}));
