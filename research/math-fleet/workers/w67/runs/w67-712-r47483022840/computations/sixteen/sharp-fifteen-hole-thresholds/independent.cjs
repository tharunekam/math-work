'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const {family,audit,pop}=require('./source.cjs');
const [narg,path,out,argc='0',harg='21']=process.argv.slice(2);
const holes=Number(harg);
const n=Number(narg), need=Number(argc),words=fs.readFileSync(path==='-'?0:path,'utf8').trim().split(/\s+/).filter(Boolean),keep=[];
const first=x=>31-Math.clz32(x&-x), cost=d=>d*(d-1)/2;
function check(T) {
 const N=T.n, masks=Array.from({length:N},()=>new Map([[0,0]]));
 // Exact maximum inside each permitted set via include/exclude recurrence on one point.
 function row(i,mask) {
  const cache=masks[i],prior=cache.get(mask);if(prior!==undefined)return prior;
  const j=first(mask),bit=1<<j,rest=mask^bit;
  const a=row(i,rest),b=bit|row(i,rest&~T.links[i][j]);
  const w=pop[a]>=pop[b]?a:b;cache.set(mask,w);return w;
 }
 const allow=Array.from({length:N},(_,i)=>T.full^(1<<i)),rows=allow.map((m,i)=>row(i,m)),missing=N*(N-1)*(N-2)/6-T.e;
 function solve() {
  let maxEdges=0,maxForks=0;
  for(const m of rows){maxEdges+=pop[m];maxForks+=cost(pop[m]);}
  if(maxEdges<need||maxForks+holes<missing)return false;
  let chosen=null,peak=-1;
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(((rows[i]>>j)&1)&&((rows[j]>>i)&1)){
   const a=row(i,allow[i]&~(1<<j)),b=row(j,allow[j]&~(1<<i));
   const x=pop[rows[i]]-pop[a],y=pop[rows[j]]-pop[b],gain=(x&&y?100:0)+x+y;
   if(gain>peak){peak=gain;chosen=[i,j,a,b];}
  }
  if(!chosen){
    audit(T,rows);
    assert(rows.reduce((s,m)=>s+cost(pop[m]),0)+holes>=missing);return true;
  }
  const [i,j,a,b]=chosen,pi=rows[i],pj=rows[j];
  allow[i]^=1<<j;rows[i]=a;
  if(solve())return true;
  allow[i]^=1<<j;rows[i]=pi;
  allow[j]^=1<<i;rows[j]=b;
  if(solve())return true;
  allow[j]^=1<<i;rows[j]=pj;return false;
 }
 return solve();
}
for(const w of words)if(check(family(n,w)))keep.push(w);
const result=keep.length?keep.join('\n')+'\n':'';
fs.writeFileSync(out,result);
console.log(JSON.stringify({n,need,holes,parents:words.length,survivors:keep.length,sha256:crypto.createHash('sha256').update(result).digest('hex')}));
