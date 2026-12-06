import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {makeCurve,heights,constants,arithmeticBounds,saturate,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';
import {logarithmBounds} from '../eleven-five-mark-classes/logarithms.mjs';
import {searchCharts} from '../eleven-five-mark-classes/charts.mjs';
import {coordinates,localClass,parity,span,squareRoot,squareRoot as isqrt} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
function verifyDescent(cfg){
 const labels=[-1n,...cfg.primes.map(BigInt)],roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],n=labels.length,piv=new Map();
 function insert(x){while(x){const i=x.toString(2).length-1;if(!piv.has(i)){piv.set(i,x);return;}x^=piv.get(i);}}
 insert(1n);
 for(const l of labels.slice(1)){const size=l===2n?8:4,bits=l===2n?3:2;let image=new Set([0]);
  function sample(x,d){const [a,b,c]=coordinates(x,d,roots).map(z=>localClass(z,l));if(a^b^c)return;const e=a|(b<<bits);if(!image.has(e))image=span([...image,e]);}
  for(const r of roots)sample(r,1n);
  for(let h=0,v=1n;h<=24&&image.size<size;h++,v*=l)for(let j=1;j<=64&&image.size<size;j++)for(const r of roots){sample(r+BigInt(j)*v,1n);sample(r-BigInt(j)*v,1n);}
  if(l===2n&&image.size<size)for(let j=-127;j<=127;j+=2)sample(BigInt(j),2n);
  if(image.size!==size)throw Error('local image order');
  const c=labels.map(z=>localClass(z,l));for(let m=1;m<1<<(2*bits);m++)if(![...image].some(a=>parity(m&a))){let v=0n;for(const[j,z]of c.entries()){if(parity(m&z))v|=1n<<BigInt(j);if(parity(m&(z<<bits)))v|=1n<<BigInt(j+n);}insert(v);}
 }
 function mask(v){let bits=v<0n?1n:0n;v=v<0n?-v:v;for(let j=1;j<n;j++)while(v%labels[j]===0n){bits^=1n<<BigInt(j);v/=labels[j];}if(squareRoot(v)**2n!==v)throw Error('square support');return bits;}
 let subgroup=new Set([0n]);const masks=[];
 for(const [x,y,d]of [...roots.slice(0,2).map(e=>[e,0n,1n]),...cfg.gens.map(r=>r.map(BigInt))]){if(y*y!==roots.reduce((v,j)=>v*(x-j*d*d),1n))throw Error('point');const [a,b]=coordinates(x,d,roots).map(mask),m=a|(b<<BigInt(n));masks.push(String(m));for(const w of [...subgroup])subgroup.add(w^m);}
 return {rankBound:2*n-piv.size-2,masks,spanSize:subgroup.size};
}
function minimumHeight9932(cfg){
 const {gcd,sqrt}=makeCurve(cfg),p=BigInt(cfg.p),q=BigInt(cfg.q),K=256n*81n*119191n**4n,mu=28;
 const upper=(1n<<BigInt(Math.ceil(3000*mu/693)))*K*q*q/((q-p)**2n);let a=0n,b=1n;while(b**3n<=upper)b*=2n;while(a+1n<b){const z=(a+b)/2n;if(z**3n<=upper)a=z;else b=z;}
 const dmax=Number(sqrt(a/q)),sieve=new Uint32Array(dmax+1);for(let i=2;i<=dmax;i++)if(!sieve[i])for(let j=i;j<=dmax;j+=i)if(!sieve[j])sieve[j]=i;
 const f0=new Map;let tmp=q;for(const t of cfg.primes.map(BigInt)){let e=0;while(tmp%t===0n){e++;tmp/=t;}if(e)f0.set(t,e);}if(tmp!==1n)throw Error('q factors');
 const {hh}=heights(cfg,true),records=[];let pairs=0;
 for(let d=1;d<=dmax;d++){const f=new Map(f0);for(let k=d;k>1;){const l=sieve[k];let e=0;while(k%l===0){k/=l;e++;}const t=BigInt(l);f.set(t,(f.get(t)||0)+2*e);}
 const D=BigInt(d),v=q*D*D,div=[1n];for(const[l,e]of f){let m=1n;const k=div.length;for(let i=1;i<=e;i++){m*=l;for(let j=0;j<k;j++)div.push(m*div[j]);}}
 for(const u of div){const w=v/u;if(u>=w||(u+w)%2n)continue;const U=(u+w)/2n,N=U*U;if(N>a||gcd(U,D)!==1n)continue;pairs++;const V=sqrt(N-p*D*D);if(V*V!==N-p*D*D)continue;const P=[N,U*V*((w-u)/2n),D],low=hh(P)[0];if(low<=14000000n)throw Error('height trial');records.push({point:P.map(String),lower:String(low)});}
 }return {mu,K:String(K),maxN:String(a),maxD:dmax,pairs,records};
}
function originSearch(row){
 const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a;},engine=factorEngine(),[p,q]=row.roots.map(BigInt),models=new Map;let tested=0,integral=0;
 for(const item of row.eligible){const [n,d]=item.slice(-2).map(BigInt),limit=(n-1n)/(q*d),options=[p,q].map(s=>{const h=g(n,s*d),A=n/h,B=s*d/h;return {A,B,product:A*(A-B)};}).sort((u,v)=>u.product<v.product?-1:1);
  function visit(k){tested++;const v=n-p*d*k,w=n-q*d*k;if(k*(n-p*d)%v||k*(n-q*d)%w)return;integral++;const j=k*(n-p*d)/v,l=k*(n-q*d)/w,y=isqrt(k*j*l);if(y*y!==k*j*l)return;const x=g(g(k-1n,j-1n),l-1n),abc=[k-1n,j-1n,l-1n].map(z=>z/x),key=String(abc);if(abc.reduce((v,s)=>v*(1n+s*x),1n)!==y*y)throw Error("square");if(!models.has(key))models.set(key,{abc:abc.map(String),marks:[]});models.get(key).marks.push([String(x),String(y)]);}
  if(limit<=1000000n){for(let k=2n;k<=limit;k++)visit(k);continue;}
  const {A,B}=options[0],factors=new Map;for(const t of [A,A-B])for(const[l,e]of engine.factor(t))factors.set(l,(factors.get(l)||0)+e);
  const entries=[...factors];function walk(i,t){if(t>A-2n*B)return;if(i===entries.length){if((A-t)%B===0n){const k=(A-t)/B;if(k<=limit)visit(k);}return;}const [l,e]=entries[i];for(let j=0;j<=e;j++,t*=l)walk(i+1,t);}walk(0,1n);
 }
 return {tested,integral,models:[...models.values()].map(r=>({...r,marks:r.marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)}))};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const r=read('certificate.json'),cfg=r.cfg,{gcd,roots,gs}=makeCurve(cfg),[,p,q]=roots;
assert.equal(p,1183924204n*119190n);assert.equal(q,119191n*1183924203n);
for(const s of cfg.primes){assert.ok(s>=2);for(let j=2;j*j<=s;j++)assert.notEqual(s%j,0);}
for(const g of [2n*p,q,q-p]){let t=g;for(const l of cfg.primes.map(BigInt))while(t%l===0n)t/=l;assert.equal(t,1n);}
assert.deepEqual(verifyDescent(cfg),r.descent);assert.equal(r.descent.spanSize,128);assert.equal(r.descent.rankBound,5);
const iso=isogenyChecks(cfg);assert.deepEqual(iso,r.iso);assert.equal(Object.values(iso.torsionCounts).reduce((g,n)=>gcd(g,BigInt(n)),0n),4n);
for(const z of [p*q,q*(q-p)])assert.notEqual(isqrt(z)**2n,z);
assert.deepEqual(minimumHeight9932(cfg),r.minimum);
const gram=heights(cfg).box,con=constants(gram);assert.deepEqual(gram,r.gram);assert.deepEqual(con,r.con);
assert.ok(60n**2n*BigInt(con.upperDet)*100n**4n*8n**5n<30n**2n*314n**4n*28n**5n*BigInt(con.scale)**5n);
const sat=saturate(cfg,29,5000);assert.deepEqual(sat,r.sat);for(const p of [3,5,7,11,13,17,19,23,29])assert.equal(sat[p].length,5);
const C=arithmeticBounds(cfg).Cplus,lg=logarithmBounds(cfg,con,C);assert.deepEqual(lg,read('logarithms.json'));
const scan=searchCharts(cfg,gram,lg,C);assert.deepEqual(scan,r.scan);assert.deepEqual(originSearch(scan),r.origins);
assert.deepEqual(allModels(scan,factorEngine()),r.divisors);
const normalized=m=>m.map(t=>[t.abc,t.marks.slice().sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)]);
assert.deepEqual(normalized(r.origins.models),normalized(r.divisors.models));
console.log(JSON.stringify({rank:5,wordBound:lg.coefficientBound,exactWords:scan.exactWords,eligible:scan.eligible.length,primitiveModels:r.origins.models}));
