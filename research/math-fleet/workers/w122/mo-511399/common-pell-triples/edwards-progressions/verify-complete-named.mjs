import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import path from 'node:path';
const here=path.dirname(fileURLToPath(import.meta.url));
function locate(dir,name){for(const e of readdirSync(dir,{withFileTypes:true})){const p=path.join(dir,e.name);if(e.isFile()&&e.name===name)return p;if(e.isDirectory()){const f=locate(p,name);if(f)return f;}}}
const {genericCover}=await import(pathToFileURL(locate(path.resolve(here,'../..'),'verify_generic_norm_cover.mjs')));
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function moodyMixedPairs(){
 const rows=[];
 for(const k of [2n,3n,4n]) for(let j=2n;j<k*k;j++){
  const O=R(k*k,j),S=div(R(k*k-1n),sub(O,R(1n)));
  if(S[1]!==1n)continue;
  const G=gcd(j-1n,S[0]-1n);
  for(let x=1n;x<=G;x++) if(G%x===0n)rows.push([k,j,x,(j-1n)/x,(S[0]-1n)/x].map(String).concat([O.map(String)]));
 }
 return {rows};
}
function singleMoodySieve(){
 const sf=x=>{let y=1;for(let p=2;p*p<=x;p++){let v=0;while(x%p===0){x/=p;v++;}if(v%2)y*=p;}return y*x;};
 const square=x=>x>=0&&Math.floor(Math.sqrt(x))**2===x;
 const out=[];for(const rr of moodyMixedPairs().rows){
 let [k,j,x,a,b]=rr.slice(0,5).map(Number),[s,t]=rr[5].map(Number);const f=sf(a*s*(s-t)),polys=[2,3,4].map(l=>[s*(l*l-1)*f*f*(t*l*l-s),s*(l*l-1)*f*t*l*l*a]);
 let bad=0;for(const m of [64,81,25,49,121,169,289,361,529,841,961,1369,1681,1849,2209,2809]){const q=new Uint8Array(m);for(let r=0;r<m;r++)q[r*r%m]=1;let good=false;for(let u=0;u<m;u++)if(polys.every(([A,B])=>q[(((A%m)*(u*u%m)+B)%m+m)%m])){good=true;break;}if(!good){bad=m;break;}}
 let finite=null;
 if(!bad&&polys.some(([A,B])=>A<0)){const [A,B]=polys.find(([A])=>A<0);finite=[];for(let u=1;A*u*u+B>0;u++)if(polys.every(([A,B])=>square(A*u*u+B)))finite.push(u);}
 out.push({k,j,x,a,b,O:[s,t],f,polys,bad,finite});
 }return out;
}
function primeTable(limit) {
  const smallest = new Int32Array(limit + 2);
  const primes = [];
  for (let p = 2; p <= limit + 1; p++) {
    if (smallest[p]) continue;
    smallest[p] = p;
    if (p <= limit) primes.push(p);
    for (let j = p*p; j <= limit+1; j += p) {
      if (!smallest[j]) smallest[j] = p;
    }
  }
  return {smallest, primes};
}

function factorOrder(order, smallest) {
  const primes = [];
  let largestPower = 1;
  while (order > 1) {
    const p = smallest[order];
    let power = 1;
    while (order % p === 0) {
      order /= p;
      power *= p;
    }
    primes.push(p);
    largestPower = Math.max(largestPower, power);
  }
  return {primes, largestPower};
}

function inverse(a, p) {
  let b=p, u=1, v=0;
  while (b) {
    const q=Math.floor(a/b);
    [a,b]=[b,a-q*b];
    [u,v]=[v,u-q*v];
  }
  return (u%p+p)%p;
}

function isSquare(value, p) {
  if (value===0) return true;
  let n=(p-1)/2, res=1;
  while (n) {
    if (n%2) res=res*value%p;
    value=value*value%p;
    n=Math.floor(n/2);
  }
  return res===1;
}

// Arithmetic in F_p[sqrt(d)]. The prime cap keeps every intermediate below 2^53.
function powerUnit(p,d,P,Q,n) {
  let u=1,v=0;
  while(n) {
    if(n%2) [u,v]=[(u*P+(v*Q%p)*d)%p,(u*Q+v*P)%p];
    [P,Q]=[(P*P+(Q*Q%p)*d)%p,(2*P*Q)%p];
    n=Math.floor(n/2);
  }
  return [u,v];
}



function unit(d){let s=root(d),p=0n,q=1n,t=s,A=1n,B=0n,C=0n,H=1n;for(;;){[A,B]=[A*t+B,A];[C,H]=[C*t+H,C];p=t*q-p;q=(d-p*p)/q;if(q===1n&&A*A-d*C*C===1n)return [A,C];t=(s+p)/q}}
function powmod(a,b,p){let v=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)v=v*a%p;return v}

function lucasIndexSolve(cap=110000,stageCap=390){
 const {smallest,primes}=primeTable(cap),buckets=Array.from({length:stageCap+1},()=>[]),bound=10n**145n;
 for(const p of primes){if(p<=5)continue;const P=(p+3)/2,Q=(p+1)/2,d=5,chi=isSquare(d,p)?1:-1;let order=p-chi;for(const v of factorOrder(order,smallest).primes)while(order%v===0){const t=powerUnit(p,d,P,Q,order/v);if(t[0]!==1||t[1]!==0)break;order/=v;}const stage=factorOrder(order,smallest).largestPower;if(stage<=stageCap)buckets[stage].push([p,P,Q,order]);}
 let live=[0n],L=1n,largest=1,tests=0;
 for(let h=1;h<=stageCap;h++){const p=h>1?smallest[h]:1;let r=h;while(r>1&&r%p===0)r/=p;
  if(h>1&&r===1){const prev=L;L*=BigInt(p);if(live.length*p>300000)throw Error('stage budget '+h);live=live.flatMap(k=>Array.from({length:p},(_,n)=>k+BigInt(n)*prev)).filter(k=>k<bound&&(L%3n||k%3n!==1n));}
  for(const [p,P,Q,o] of buckets[h]){const cache=new Map;live=live.filter(j=>{tests++;const v=Number(j%BigInt(o));if(!cache.has(v)){const [a,b]=powerUnit(p,5,P,Q,v),z=(a+5*b)%p;cache.set(v,isSquare((2*(5*(z*z%p)+27))%p,p));}return cache.get(v);});if(!live.length)break;}
  largest=Math.max(largest,live.length);if(!live.length||L>=bound){if(live.some(j=>j>5000n))throw Error('large exact exponent');const sol=[];
  for(const j of live){let u=1n,t=4n;for(let a=0n;a<j;a++)[u,t]=[t,3n*t-u];const v=(5n*u*u+27n)/2n,w=(u*u+4n)/5n;if(u%2n&&root(v)**2n===v&&root(w)**2n===w)sol.push([String(j),String(u),String(root(v)),String(root(w))]);}return{cap,stage:h,L:String(L),tests,largest,sol};}
 }throw Error('insufficient stage');}
function singleCharts(z,p,q){let hits=[],ratios=0;for(let j=2n;j*q<z;j++){const m1=z-p*j,m2=z-q*j,u=(z-p)*j,v=(z-q)*j;if(u%m1||v%m2)continue;ratios++;const B=u/m1,C=v/m2,W=j*B*C,y=root(W);if(y*y!==W)continue;const x=gcd(gcd(j-1n,B-1n),C-1n);hits.push({j:String(j),abc:[(j-1n)/x,(B-1n)/x,(C-1n)/x].map(String),x:String(x),y:String(y)});}return{ratios,hits};}
function finiteLogSearch(catalogSource) {
 const start=catalogSource.indexOf('export {');
 if(start<0)throw Error('catalog module');
 return Function(catalogSource.slice(0,start)+"function moodyFinite(Mcap){const es=[0n,70n,270n],E=jacobian(es),gens=[[14n,448n,1n],[20n,500n,1n]],cache=gens.map(P=>{const a=[null];for(let i=1;i<=Mcap;i++)a.push(E.add(a.at(-1),P));return a;});\n let words=0,visits=0,eligible=0,square=0;const out=new Map;for(let i=0;i<=Mcap;i++)for(let j=i?-Mcap:0;j<=Mcap;j++){words++;const a=cache[0][i],b=cache[1][Math.abs(j)],B=j<0?[b[0],-b[1],b[2]]:b,Q=E.add(a,B,true);\n for(let t=-1;t<3;t++){const q=t===-1?Q:E.shift(Q,t);if(!q)continue;visits++;const[N,D]=rat(...q);if(N<=270n*D||150n*D*D>=N-270n*D)continue;eligible++;\n const [x,y]=rat(N-270n*D,50n*D),v=isqrt(x),u=isqrt(y);if(v*v!==x||u*u!==y||v*v<=5n*u*u||12n*(v*v-u*u)*u**4n>=(v*v+3n*u*u)**2n)continue;square++;\n const [nd,dd]=rat(v*v+3n*u*u,4n*v*v),ok=[2n,3n,4n].every(k=>{const [nn,d]=rat(k*k*nd-dd,(k*k-1n)*dd);return nn>0n&&isqrt(nn)**2n===nn&&isqrt(d)**2n===d;});if(!ok)continue;out.set(String([u,v]),{word:[i,j,t],s:[u,v].map(String),d:[nd,dd].map(String),Z:[N,D].map(String)});\n }}return{words,visits,eligible,square,candidates:[...out.values()]};}const roots=[0n,70n,270n],M={roots,rank:2,op:jacobian(roots),gens:[[14n,448n,1n],[20n,500n,1n]],exp:2,extra:[null]},heights=canonicalBounds(M),angles=logs(M,600),lattices=[lattice(angles,550,180),lattice(angles,16,4)]; if(angles.period[0]*1000n<=10n**600n)throw Error('period'); const cap=([C,H])=>Number(isqrt((694n*BigInt((270n+(2000n*10n**BigInt(C)/10n**BigInt(H))**2n+1n).toString(2).length)+11000n)/heights.lower))+1;const caps=[[550,180],[16,4]].map(cap);if(caps[0]>=10000)throw Error('stage');return {certificate:{heights,angles,lattices,caps},finite:moodyFinite(caps[1])};")();
}
const catalog=readFileSync(path.resolve(here,'../origin-catalog/origin-catalog.mjs'),'utf8');
const local=singleMoodySieve(),lucas=lucasIndexSolve(), middle=finiteLogSearch(catalog),final=singleCharts(177451n,211n,841n);
const fixed=genericCover([3,4,844]);
const output={local,lucas,...middle,final,fixed};
const encode=(k,x)=>typeof x==='bigint'?x.toString():x;
if(JSON.stringify(output,encode)!==JSON.stringify(JSON.parse(readFileSync(path.join(here,'complete-named-inputs.json'),'utf8'))))throw Error('named-input replay differs');
console.log(JSON.stringify({origins:local.length,localExclusions:local.filter(r=>r.bad).length,lucas:lucas.sol,wordBox:middle.certificate.caps.at(-1),remainingMiddle:final.hits,positive:fixed.marks}));
