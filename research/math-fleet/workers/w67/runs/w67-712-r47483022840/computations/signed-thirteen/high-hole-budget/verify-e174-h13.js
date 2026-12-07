'use strict';

const choose2 = n => n*(n-1)/2;
const choose3 = n => n*(n-1)*(n-2)/6;
const first = mask => 31-Math.clz32(mask&-mask);
const pop = new Uint8Array(1<<16);
for(let mask=1;mask<pop.length;mask++) pop[mask]=1+pop[mask&(mask-1)];
function family(n,word) {
  if(word.length!==choose3(n)||!/^[01]+$/.test(word))throw Error('bad lexical word');
  const full=(1<<n)-1,edges=[],degree=Array(n).fill(0),pairs=[],ix=Array.from({length:n},()=>new Int16Array(n));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){ix[i][j]=ix[j][i]=pairs.length;pairs.push([i,j]);}
  const links=Array.from({length:n},()=>new Uint16Array(n));
  for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1'){
    degree[a]++;degree[b]++;degree[c]++;
    for(const [x,y,z]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])links[x][y]|=1<<z;
    edges.push({a,b,c,mask:(1<<a)|(1<<b)|(1<<c),pairs:[ix[a][b],ix[a][c],ix[b][c]]});
  }
  return {n,word,full,edges,degree,pairs,ix,links,e:edges.length};
}

function audit(T,rows) {
  if(rows.length!==T.n||rows.some((s,i)=>s<0||s>T.full||(s>>i&1)))throw Error('bad arcs');
  for(let i=0;i<T.n;i++)for(let j=i+1;j<T.n;j++) {
    if((rows[i]>>j&1)&&(rows[j]>>i&1))throw Error('opposite arcs');
    let K=T.links[i][j]&~((1<<(j+1))-1);
    for(let s=K;s;s&=s-1){let k=first(s);if(T.links[i][k]&T.links[j][k]&K)throw Error('ordinary tetrahedron');}
  }
  for(const {a,b,c}of T.edges)if(((rows[a]>>b&1)&&(rows[a]>>c&1))||((rows[b]>>a&1)&&(rows[b]>>c&1))||((rows[c]>>a&1)&&(rows[c]>>b&1)))throw Error('ordinary fork');
}



const cost=n=>n*(n-1)/2;
function check(T, budget) {
 let visits=0;
 const N=T.n, masks=Array.from({length:N},()=>new Map([[0,0]]));
 // Exact maximum inside each permitted set via include/exclude recurrence on one point.
 function row(i,mask) {
  const cache=masks[i],prior=cache.get(mask);if(prior!==undefined)return prior;
  const j=first(mask),bit=1<<j,rest=mask^bit;
  const a=row(i,rest),b=bit|row(i,rest&~T.links[i][j]);
  const w=pop[a]>=pop[b]?a:b;cache.set(mask,w);return w;
 }
 const allow=Array.from({length:N},(_,i)=>T.full^(1<<i)),rows=allow.map((m,i)=>row(i,m)),missing=N*(N-1)*(N-2)/6-T.e;
 function solve() { visits++;
  let maxEdges=0,maxForks=0;
  for(const m of rows){maxEdges+=pop[m];maxForks+=cost(pop[m]);}
  if(maxForks+budget<missing)return false;
  let chosen=null,peak=-1;
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(((rows[i]>>j)&1)&&((rows[j]>>i)&1)){
   const a=row(i,allow[i]&~(1<<j)),b=row(j,allow[j]&~(1<<i));
   const x=pop[rows[i]]-pop[a],y=pop[rows[j]]-pop[b],gain=(x&&y?100:0)+x+y;
   if(gain>peak){peak=gain;chosen=[i,j,a,b];}
  }
  if(!chosen){
    audit(T,rows);
    if(rows.reduce((s,m)=>s+cost(pop[m]),0)+budget<missing)throw Error('bad witness');return true;
  }
  const [i,j,a,b]=chosen,pi=rows[i],pj=rows[j];
  allow[i]^=1<<j;rows[i]=a;
  if(solve())return true;
  allow[i]^=1<<j;rows[i]=pi;
  allow[j]^=1<<i;rows[j]=b;
  if(solve())return true;
  allow[j]^=1<<i;rows[j]=pj;return false;
 }
 const possible=solve();return {possible,visits};
}

const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const words=fs.readFileSync(path.join(__dirname,"ordinary174.txt"),"utf8").trim().split(/\s+/);
const results=words.map(w=>{const t=family(13,w);assert.equal(t.e,174);return check(t,13);});
assert.equal(words.length,138);assert.equal(results.filter(r=>r.possible).length,0);
assert.equal(results.reduce((s,r)=>s+r.visits,0),1922);console.log(JSON.stringify({parents:138,visits:1922,feasible:0}));
