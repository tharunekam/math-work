import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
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

function compact(r){return [r.abc,r.marks,r.classes.map(q=>q.method==='paired'&&Object.keys(q).length===4?[0,...q.squarefree,q.orbit_pairs,q.max_index]:q.method==='single'&&Object.keys(q).length===5?[1,...q.squarefree,q.orbits,q.stage,q.modular_tests]:q)]}
const cert=read('./all-input-ratio-closure.json');
const starts=read('./two-small-ordinates-summary.json').chunks.flatMap(z=>read('./'+z.file));
const run=rows=>{const jobs=signatures(rows.map(([abc,marks])=>({abc,marks})));return qualify(jobs,scanDirect(jobs.map(z=>z.ratio)))};
const first=run(starts);assert.deepEqual(first.stats,cert.initial);assert.deepEqual(first.extra,cert.extra);
const initial=new Set(starts.map(z=>String(z[0])));
const external=[...new Set(first.extra.map(q=>String(q.destination[0])).filter(k=>!initial.has(k)))].sort();
assert.deepEqual(external,cert.certificates.map(z=>String(z[0])).sort());assert.equal(external.length,25);
for(const row of cert.certificates){assert.deepEqual(compact(genericCover(row[0])),row);assert.equal(row[1].length,2);}
const second=run(cert.certificates);assert.deepEqual(second.stats,cert.returns);assert.deepEqual(second.extra,cert.edges);
const all=new Set([...initial,...external]);assert.equal(all.size,5067);for(const q of second.extra)assert(all.has(String(q.destination[0])));
console.log(JSON.stringify({charts:all.size,initial:cert.initial,external:cert.returns}));
