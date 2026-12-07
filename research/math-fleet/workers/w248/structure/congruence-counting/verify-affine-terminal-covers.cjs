'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
const {affineCover}=require('./verify-affine-upper-sections.cjs');
function divisors(n){let v=[];for(let i=2;i<=n;i++)if(n%i===0){v.push(i);while(n%i===0)n/=i;}return v;}

function fitAll(X,n,small){
 const mod=(x,m)=>(x%m+m)%m,gcd=(a,b)=>b?gcd(b,a%b):a;
 const primes=divisors(n).filter(p=>p>=7);
 for(const p of primes){const v=affineCover(X,p);if(v)return {m:p,c:v.c,t:v.t};}
 function search(m,requireMatching){
   const rows=[...new Map(X.map(v=>{const w=v.map(x=>mod(x,m));return [w.join(),w]})).values()];
   const id=c=>c.reduce((s,v)=>s*m+v,0);
   const fail=new Set();
   if(requireMatching)for(const v of small.filter(v=>v.n===m))for(const [L]of v.failures)fail.add(v.lambda+'|'+id(L));
   for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){
     if(gcd(m,gcd(gcd(a,b),gcd(c,d)))!==1)continue;
     const L=[a,c,b,d],idx=id(L),op=id(L.map(t=>mod(-t,m)));if(idx>op)continue;
     const vec=[a,b,c,d];let lev=null,good=true;
     for(const v of rows){const z=mod(v[0]*a+v[1]*b+v[2]*c+v[3]*d,m),t=Math.min(z,m-z);
       if(lev===null)lev=t;else if(lev!==t){good=false;break;}}
     if(good&&!fail.has(lev+'|'+idx))return {m,c:vec,t:lev};
   }
   return null;
 }
 for(const m of [8,9,10,12,15,25].filter(m=>n%m===0)){let z=search(m,false);if(z)return z;}
 for(const m of [2,3,4,5,6].filter(m=>n%m===0)){let z=search(m,true);if(z)return z;}
 return null;
}
function checked(file){
 const q=JSON.parse(fs.readFileSync(file,'utf8')),bytes=zlib.gunzipSync(Buffer.from(q.gzip_base64,'base64'));
 if(crypto.createHash('sha256').update(bytes).digest('hex')!==q.sha256)throw Error('checksum '+file);
 return bytes.toString('utf8');
}
function check(){
 const dir=path.resolve(__dirname,'../../enumeration/row-fiber');
 const small=JSON.parse(fs.readFileSync(path.join(__dirname,'all-affine-moduli-census.json'),'utf8')).small;
 const rows=[],tails=[];
 for(const f of fs.readdirSync(dir).filter(x=>/^signed-row-fibers-\d+-\d+\.json$/.test(x))){
   const [lo,hi]=f.match(/\d+/g).map(Number);
   if(hi<1025||lo>1300)continue;
   for(const line of checked(path.join(dir,f)).trim().split('\n')){
     const q=JSON.parse(line),n=q.n,X=q.terminal,k=X.length;if(n<1025||n>1300)continue;
     if(k!==q.signed.at(-1)||k!==new Set(X.map(x=>x.join())).size)throw Error('size');
     const fit=fitAll(X,n,small);
     if(fit){rows.push([n,k,'affine',fit.m,fit.c,fit.t]);continue;}
     let done=false;
     for(const p of divisors(n).filter(p=>p>=11)){
       const lower=[...new Set(X.map(v=>v[2]%p))].sort((a,b)=>a-b);
       if(lower.length!==3||lower[0]!==0||lower[1]+lower[2]!==p)continue;
       const l=lower[1],square=l*l%p;
       if(square*square%p===1)continue;
       let t=1;while(t<p&&t*square%p!==1)t++;
       if(t===p)throw Error('inverse');
       rows.push([n,k,'three',p,l,t]);done=true;break;
     }
     if(!done)throw Error('unclassified '+n);
   }
 }
 rows.sort((a,b)=>a[0]-b[0]);
 if(rows.length!==276||rows.some((r,i)=>r[0]!==1025+i))throw Error('interval');
 for(const n of [1035,1105]){
   const q=JSON.parse(checked(path.join(dir,'upper-'+n+'.json')));
   for(let j=q.j;j<q.rank.length;j++){
     const X=q.selected.filter(x=>x[0]>=j).map(x=>x.slice(1));
     if(X.length!==q.rank.slice(j).reduce((a,b)=>a+b,0))throw Error('upper cardinality');
     tails.push([n,j,X.length,fitAll(X,n,small)]);
   }
 }
 const result={rows,tails},saved=JSON.parse(fs.readFileSync(path.join(__dirname,'affine-terminal-covers-1025-1300.json'),'utf8'));
 if(JSON.stringify(result)!==JSON.stringify(saved))throw Error('record mismatch');
 return {levels:rows.length,affine:rows.filter(r=>r[2]==='affine').length,three:rows.filter(r=>r[2]==='three'),terminal:rows.reduce((s,v)=>s+v[1],0),coveredTails:tails.filter(r=>r[3]).length};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={check,fitAll};
