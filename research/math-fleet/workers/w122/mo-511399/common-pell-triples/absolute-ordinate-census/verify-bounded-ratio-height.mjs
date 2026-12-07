import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const data=JSON.parse(readFileSync(new URL('./bounded-ratio-height.json',import.meta.url),'utf8'));
function ratioWindows(inputHeight,ordinateHeight) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const fractions=H=>{const r=[];for(let p=2;p<=H;p++)for(let q=1;q<p;q++)if(gcd(p,q)===1)r.push([p,q]);return r};
 const height=fractions(inputHeight),ordinate=fractions(ordinateHeight),rows=[];
 const minProduct=z=>(1+z)*(1+2*z)*(1+3*z);
 for(const [u,x] of height)for(const [m,n] of ordinate){
  if(n*n*u**3<=m*m*x**3||n*n*minProduct(u)>m*m*minProduct(x))continue;
  const X=BigInt(x),U=BigInt(u),M=BigInt(m*m),N=BigInt(n*n),ok=a=>N*(1n+a*U)**3n<M*(1n+a*X)**3n;
  let lo=0n,hi=1n;while(ok(hi))hi*=2n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(ok(mid))lo=mid;else hi=mid}
  if(lo)rows.push([x,u,m,n,Number(lo)]);
 }
 return {pairs:height.length*ordinate.length,rows};
}
function reducedSearch(rows) {
 const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a),mod=(a,b)=>(a%b+b)%b;
 function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const t=(x+n/x)>>1n;if(t>=x)return x;x=t}}
 const cap=rows.reduce((s,[x,u,m,n,a])=>Math.max(s,1+a*u,m,n,u-x),2),spf=new Uint32Array(cap+1);
 for(let p=2;p<=cap;p++)if(!spf[p])for(let q=p;q<=cap;q+=p)if(!spf[q])spf[q]=p;
 const entries=[];let linear=0,divisors=0,raw=0,marked=0;
 for(const job of rows){
  const [t,T,m,n,am]=job,X=BigInt(t),U=BigInt(T),M=BigInt(m*m),N=BigInt(n*n),points=[];let rawHere=0;
  for(let a=1;a<=am;a++){
   const A=BigInt(a),c=N*(1n+A*U),d=M*(1n+A*X),L=c*U*U-d*X*X,B=d*X-c*U;if(L<=0n)continue;
   const g=gcd(L,B),ell=L/g,b0=B/g,k=c*d*(U-X)**2n;if(k%(g*g))continue;const v=k/(g*g);
   if(gcd(v,ell)!==1n||mod(v-b0*b0,ell))continue;
   const high=root(v-1n),m0=ell*(A+1n)-b0,low0=m0>0n?m0:1n,low=low0+mod(-b0-low0,ell);if(low>high)continue;
   function inspect(p){
    if(p<low||p>high||mod(p+b0,ell)||v%p)return;const q=v/p;if(mod(q+b0,ell))return;
    const b=(p+b0)/ell,c=(q+b0)/ell;
    if(!(A<b&&b<c))throw Error('unordered raw coefficients');
    const common=gcd(A,gcd(b,c)),F=z=>(1n+A*z)*(1n+b*z)*(1n+c*z),Y=F(X),Z=F(U);
    if(M*Y!==N*Z)throw Error('ordinate ratio');rawHere++;const y=root(Y);if(y*y!==Y)return;
    const z=root(Z);if(z*z!==Z)throw Error('second ordinate');
    points.push([[A/common,b/common,c/common].map(String),[String(X*common),String(y)],[String(U*common),String(z)]]);
   }
   if(high-low<10000n*ell){for(let p=low;p<=high;p+=ell){linear++;inspect(p)}}
   else{
    const fac=new Map;for(let [s,e] of [[m,2],[n,2],[T-t,2],[1+a*t,1],[1+a*T,1]])while(s>1){const p=spf[s];fac.set(p,(fac.get(p)||0)+e);s/=p}
    let rem=g;for(const [p,e] of fac){const P=BigInt(p);let expo=e;while(rem%P===0n){rem/=P;expo-=2}if(expo<0)throw Error('negative exponent');if(expo)fac.set(p,expo);else fac.delete(p)}if(rem!==1n)throw Error('unfactored gcd');
    const factors=[...fac].sort((a,b)=>b[0]-a[0]).map(([p,e])=>[BigInt(p),e]);
    function enumerate(i,p){if(p>high)return;if(i===factors.length){if(p>=low){divisors++;inspect(p)}return}const [z,e]=factors[i];let d=p;for(let j=0;j<=e&&d<=high;j++){enumerate(i+1,d);d*=z}}
    enumerate(0,1n);
   }
  }
  raw+=rawHere;marked+=points.length;if(rawHere)entries.push([job,rawHere,points]);
 }
 return {linear,divisors,raw,marked,entries};
}
function scanDirect(rows) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const t=(x+n/x)>>1n;if(t>=x)return x;x=t}}
 const entries=[];let choices=0n,raw=0,marked=0;
 for(const item of rows){
  const [xx,uu,mm,nn,aa]=item,X=BigInt(xx),U=BigInt(uu),m=BigInt(mm),n=BigInt(nn),limit=BigInt(aa),points=[];let rawHere=0;
  for(let a=1n;a<=limit;a++){
   const F=n*n*(1n+a*U),G=m*m*(1n+a*X),L=F*U*U-G*X*X,B=G*X-F*U;
   if(L<=0n)continue;
   const left=B>=a*L?B/L+1n:a+1n, right=(B+root(F*G*(U-X)**2n-1n))/L;
   if(left>right)continue;
   choices+=right-left+1n;
   let den=F*U*(1n+left*U)-G*X*(1n+left*X),num=G*(1n+left*X)-F*(1n+left*U);
   const last=den+L*(right-left);
   for(;den<=last;den+=L,num+=B){
    if(num%den!==0n)continue;
    const b=(den+B)/L,c=num/den;if(!(a<b&&b<c))throw Error('ordering');
    rawHere++;const evalAt=z=>(1n+a*z)*(1n+b*z)*(1n+c*z),Y=evalAt(X),Z=evalAt(U);
    if(m*m*Y!==n*n*Z)throw Error('ratio');
    const y=root(Y);if(y*y!==Y)continue;const z=root(Z);if(z*z!==Z)throw Error('ordinate');
    const h=gcd(a,gcd(b,c));points.push([[a/h,b/h,c/h].map(String),[String(X*h),String(y)],[String(U*h),String(z)]]);
   }
  }
  raw+=rawHere;marked+=points.length;if(rawHere)entries.push([item,rawHere,points]);
 }
 return {choices:String(choices),raw,marked,entries};
}

const search=ratioWindows(128,128);
assert.equal(search.pairs,25210441);assert.equal(search.rows.length,94402);
const tables=[];let raw=0,marked=0,linear=0,divisors=0;
for(let i=0;i<search.rows.length;i+=1000){
 const r=reducedSearch(search.rows.slice(i,i+1000));
 tables.push(...r.entries);raw+=r.raw;marked+=r.marked;linear+=r.linear;divisors+=r.divisors;
}
const sortedPoints=points=>points.map(p=>p.flat(2).join(':')).sort();
const canonical=entries=>entries.map(([e,r,points])=>[e,r,sortedPoints(points)]);
assert.deepEqual(canonical(tables),data.scalings);
assert.deepEqual([linear,divisors,raw,marked],[406700771,44088198,75297,144]);
const small=scanDirect(search.rows.filter(e=>e[1]<=80&&e[2]<=80));
assert.deepEqual(canonical(small.entries),canonical(tables.filter(([e])=>e[1]<=80&&e[2]<=80)));
assert.deepEqual([small.choices,small.raw,small.marked],['971221974',30644,73]);

const models=[...new Set(tables.flatMap(([e,n,ps])=>ps.map(q=>String(q[0]))))].sort();
assert.deepEqual(models,data.fields.map(q=>String(q.abc)).sort());
assert.equal(models.length,137);
const freq={},by=new Map();let classes=0,inputs=0;
for(const c of data.fields){
 assert.deepEqual(genericCover(c.abc),c);classes+=c.classes.length;inputs+=c.marks.length;
 freq[c.marks.length]=(freq[c.marks.length]||0)+1;by.set(String(c.abc),c.marks.length);
}
assert.deepEqual([classes,inputs,freq],[640,323,{2:100,3:27,4:8,5:2}]);
for(const [e,n,ps] of tables)for(const [abc,v,w] of ps){
 const r=data.fields.find(c=>String(c.abc)===String(abc));
 assert(r.marks.some(q=>String(q)===String(v))&&r.marks.some(q=>String(q)===String(w)));
}
const minima=[];
for(let target=2;target<=5;target++){
 let level=Infinity,controls=[];
 for(const [job,n,points] of tables)for(const [abc,x,u] of points){
  if(by.get(String(abc))<target)continue;
  const h=Math.max(job[1],job[2]);if(h<level){level=h;controls=[]}
  if(level===h)controls.push([abc,x,u]);
 }
 assert.equal(controls.length,1);minima.push([level,controls[0]]);
}
assert.deepEqual(minima,data.minima);
console.log(JSON.stringify({models:models.length,freq,classes,inputs,minima}));
