import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {ordinateRange} from './verify-ordinate-census.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function signatures(charts){
 const gcd=(a,b)=>b?gcd(b,a%b):a,jobs=[];
 for(const row of charts){for(let k=0;k<row.marks.length;k++)for(let i=0;i<k;i++){
  const [X,Y]=row.marks[i].map(BigInt),[U,Z]=row.marks[k].map(BigInt),h=gcd(X,U),v=gcd(Y,Z),x=X/h,u=U/h,m=Z/v,n=Y/v;
  const okay=a=>n*n*(1n+a*u)**3n<m*m*(1n+a*x)**3n;
  if(x>=u||n*n*u**3n<=m*m*x**3n)throw Error('incompatible signature');
  let lo=0n,hi=1n;while(okay(hi))hi*=2n;
  while(hi-lo>1n){const t=(hi+lo)/2n;if(okay(t))lo=t;else hi=t}
  jobs.push({abc:row.abc.map(String),source:[String(X),String(U)],ratio:[x,u,m,n,lo].map(String)});
 }}
 return jobs;
}
function cubeSource(ledger){
 function root(n){let a=n,b=(a+1n)/2n;while(b<a){a=b;b=(a+n/a)/2n}return a}
 return ledger.map(r=>({abc:r.abc,marks:r.marks.map(xx=>{const x=BigInt(xx),Y=r.abc.reduce((v,a)=>v*(1n+BigInt(a)*x),1n),y=root(Y);if(y*y!==Y)throw Error('not a marked input');return [String(x),String(y)]})}))
}
function qualify(jobs,result){
 const extra=[],counts=[],distinct=new Map;
 for(let i=0;i<jobs.length;i++){
  const j=jobs[i],entry=result.entries[i];if(!entry||String(entry[0])!==String(j.ratio))throw Error('missing signature');
  const [e,raw,points]=entry;let found=false;
  for(const p of points){if(String(p[0])!==String(j.abc)||p[1][0]!==j.source[0])extra.push({source:j.abc,pair:j.source,destination:p});else found=true}
  if(!found)throw Error('lost source');counts.push([raw,points.length]);
  const key=e.slice(0,4).join(',');if(distinct.has(key)&&distinct.get(key)!==points.length)throw Error('inconsistent shape');distinct.set(key,points.length);
 }
 const frequency={};for(const count of distinct.values())frequency[count]=(frequency[count]||0)+1;
 return {stats:{cases:jobs.length,choices:result.choices,raw:result.raw,marked:result.marked,distinct:distinct.size,frequency},counts,extra};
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

const data=read('./two-ratio-shapes.json');
const ledger=read('./two-input-ordinate-ratios.json').ledger;
const twelve=signatures(cubeSource(ledger));
const five=qualify(twelve,scanDirect(twelve.map(z=>z.ratio)));
assert.deepEqual(five,data.five);
assert.equal(five.stats.choices,'2512242');assert.equal(five.extra.length,0);
const search=ordinateRange(1,100000,2);
const models=[...new Map(search.hits.map(z=>[String(z.abc),z])).values()].sort((a,b)=>a.abc[2]-b.abc[2]||a.abc[0]-b.abc[0]||a.abc[1]-b.abc[1]);
assert.equal(models.length,5042);
const jobs=signatures(models),direct=qualify(jobs,scanDirect(jobs.map(z=>z.ratio)));
assert.deepEqual(direct,data.small);
assert.deepEqual(direct.stats,{cases:5278,choices:'30187720',raw:8822,marked:5350,distinct:5254,frequency:{1:5206,2:48}});
const blocks=[];for(let i=0;i<jobs.length;i+=500)blocks.push(reducedSearch(jobs.slice(i,i+500).map(z=>z.ratio.map(Number))));
const other=qualify(jobs,{entries:blocks.flatMap(z=>z.entries),raw:blocks.reduce((s,z)=>s+z.raw,0),marked:blocks.reduce((s,z)=>s+z.marked,0),choices:null});
const edgeText=x=>x.map(z=>[z.source,z.pair,z.destination].flat(5).join(':')).sort();
assert.deepEqual(other.counts,direct.counts);assert.deepEqual(edgeText(other.extra),edgeText(direct.extra));
const known=new Set(models.map(z=>String(z.abc))),external=[...new Set(direct.extra.map(z=>String(z.destination[0])))].filter(z=>!known.has(z)).sort();
assert.deepEqual(external,data.fields.map(z=>String(z.abc)).sort());assert.equal(external.length,24);
for(const row of data.fields){assert.deepEqual(genericCover(row.abc),row);assert.equal(row.marks.length,2);}
console.log(JSON.stringify({twelve:five.stats,small:direct.stats,external:external.length}));
