'use strict';
function pc(x){let n=0;while(x){x&=x-1;n++}return n}
function canonical(g){
 const n=g.length, classes=new Map();
 for(let i=0;i<n;i++){const d=pc(g[i]);if(!classes.has(d))classes.set(d,[]);classes.get(d).push(i)}
 function refine(part) {
  for(;;){const masks=part.map(c=>c.reduce((z,i)=>z|1<<i,0)),out=[];
   for(const cell of part){ const bins=new Map();for(const v of cell){const key=masks.map(m=>String.fromCharCode(48+pc(g[v]&m))).join('');if(!bins.has(key))bins.set(key,[]);bins.get(key).push(v)}for(const k of [...bins.keys()].sort())out.push(bins.get(k))}
   if(out.length===part.length)return out;part=out;
  }
 }
 function walk(part){part=refine(part);const j=part.findIndex(c=>c.length>1);
  if(j<0){const p=part.map(c=>c[0]);let k='';for(let i=1;i<n;i++)for(let l=0;l<i;l++)k+=(g[p[i]]>>p[l])&1;return k}
  let best=null;const cell=part[j];for(const v of cell){const k=walk([...part.slice(0,j),[v],cell.filter(w=>w!==v),...part.slice(j+1)]);if(best===null||k<best)best=k}return best
 }
 return walk([...classes.keys()].sort((a,b)=>a-b).map(d=>classes.get(d)))
}
function fromKey(k,n){const g=Array(n).fill(0);let p=0;for(let i=1;i<n;i++)for(let j=0;j<i;j++)if(k[p++]==='1'){g[i]|=1<<j;g[j]|=1<<i}return g}
function standaloneTemplates(){let curr=[''];const counts=[];for(let n=0;n<10;n++){const next=new Set;let extensions=0;
 for(const key of curr){const g=fromKey(key,n),U=(1<<n)-1,independent=[];for(let s=0;s<=U;s++){if(pc(s)!==4)continue;let ok=true;for(let a=s;a;a&=a-1)if(g[31-Math.clz32(a&-a)]&s){ok=false;break}if(ok)independent.push(s)}
  for(let X=0;X<=U;X++){if(pc(X)>4||independent.some(t=>(t&X)===0))continue;let ok=true;for(let a=X;a;a&=a-1){const i=31-Math.clz32(a&-a);if((g[i]&X)||pc(g[i])===4){ok=false;break}}
   if(!ok)continue;const h=[...g.map((v,i)=>v|(((X>>i)&1)<<n)),X];if(n===9&&h.reduce((z,v)=>z+pc(v),0)!==30)continue;extensions++;next.add(canonical(h));
  }
 }
 curr=[...next].sort();counts.push([n+1,curr.length,extensions])
}return {counts,templates:curr}}
function baseTemplates(n,f,red,blue){const seen=new Set;for(let k=0;k<1<<(n*(n-1)/2);k++){let h=Array(n).fill(0),off=0;for(let i=1;i<n;i++)for(let j=0;j<i;j++)if(k>>off++&1){h[i]|=1<<j;h[j]|=1<<i}
if(f(h,red,blue))seen.add(canonical(h))}return [...seen].sort()}
function clique(h,s,red){for(let z=s;z;z&=z-1){let i=31-Math.clz32(z&-z),others=s^(1<<i);if(red?(others&~h[i]):(others&h[i]))return false}return true}
function good(h,kr,kb){for(let s=1;s<1<<h.length;s++){const n=pc(s);if((n===kr&&clique(h,s,true))||(n===kb&&clique(h,s,false)))return false}return true}
function smallTemplates(n,r,b){let keys=[''];for(let k=0;k<n;k++){const next=new Set;for(let s of keys){const g=fromKey(s,k);for(let m=0;m<1<<k;m++){let h=[...g.map((v,i)=>v|((m>>i&1)<<k)),m];if(good(h,r,b))next.add(canonical(h))}}keys=[...next].sort()}return keys}
function induced(g,m){let ix=[];for(let a=m;a;a&=a-1)ix.push(31-Math.clz32(a&-a));return ix.map(i=>ix.reduce((z,j,h)=>z|((g[i]>>j&1)<<h),0))}
function edgeCount(g,m){let e=0;for(let a=m;a;a&=a-1)e+=pc(g[31-Math.clz32(a&-a)]&m);return e/2}
function rowDictionary(templates){const D={};for(const key of templates){const g=fromKey(key,10);for(let i=0;i<10;i++){const d=pc(g[i]),m=1023 &~(g[i]|1<<i),k=canonical(induced(g,m));D[d]??={};let ent=D[d][k]??={e:edgeCount(g,m),num:0};ent.num++}}return D}
function triangleCount(g){let s=0;for(let i=0;i<g.length;i++)s+=edgeCount(g,g[i]);return s/3}
function automorphisms(g){
 const n=g.length,img=[],out=[];function rec(i,used){if(i===n){out.push(img.slice());return}
 for(let m=0;m<n;m++){if((used>>m&1)||pc(g[m])!==pc(g[i]))continue;let ok=true;for(let j=0;j<i;j++)if(((g[i]>>j)^(g[m]>>img[j]))&1){ok=false;break}if(!ok)continue;img.push(m);rec(i+1,used|1<<m);img.pop()}}
 rec(0,0);return out
}
function permMasks(perms,n){return perms.map(p=>Array.from({length:1<<n},(_,m)=>{let z=0;for(let a=m;a;a&=a-1)z|=1<<p[31-Math.clz32(a&-a)];return z}))}
function allRows(k,A,L,rows){const j=12-k, g=Array(13).fill(0);g[0]=(1<<k+1)-2;
 for(let i=0;i<k;i++){g[i+1]=1|(A[i]<<1)|(rows[i]<<(k+1))}
 for(let b=0;b<j;b++){let z=L[b]<<(k+1);for(let i=0;i<k;i++)if(rows[i]>>b&1)z|=1<<(i+1);g[k+b+1]=z}
 return g
}
function glueAnti(k,A,L,mine,cb){
 const j=12-k,W=(1<<j)-1,goal=mine-k-A.reduce((z,v)=>z+pc(v),0)/2-L.reduce((z,v)=>z+pc(v),0)/2;
 const valid=Array.from({length:1<<j},(_,m)=>{for(let t=m;t;t=(t-1)&m)if(pc(t)===3&&clique(L,t,true))return false;return true});
 const ind=Array.from({length:1<<j},(_,m)=>clique(L,m,false)),cl=Array.from({length:1<<j},(_,m)=>clique(L,m,true));
 const opts=A.map((row,i)=>Array.from({length:1<<j},(_,m)=>m).filter(m=>valid[m]&&1+pc(row)+pc(m)>=k&&1+pc(row)+pc(m)<=8));
 const kAuto=automorphisms(A), jAuto=permMasks(automorphisms(L),j);const rows=[], cnt=Array(j).fill(0), antiTrip=[];
 for(let i=0;i<k;i++)antiTrip.push(Array.from({length:1<<i},(_,m)=>m).filter(m=>pc(m)===2&&clique(A,m|1<<i,false)));
 let sol=0,nodes=0;
 function search(i,tot,autos){nodes++;if(i===k){if(tot!==goal)return;for(let q=0;q<j;q++)if(cnt[q]+pc(L[q])<k||cnt[q]+pc(L[q])>8)return;for(const perm of kAuto){for(const act of jAuto){let cmp=0;for(let q=0;q<k;q++){const d=act[rows[perm[q]]]-rows[q];if(d){cmp=d;break}}if(cmp<0)return}}sol++;if(cb)cb(rows);return}
 for(let m of opts[i]){if(autos.some(act=>act[m]<m))continue;
 const num=tot+pc(m);if(num>goal||num+(k-i-1)*j<goal)continue;
 let ok=true;for(let w=0;w<i;w++)if(A[i]>>w&1?!ind[m&rows[w]]:!cl[W&~(m|rows[w])]){ok=false;break}if(!ok)continue;
 for(const t of antiTrip[i]){let u=t, x=m;while(u){const j=31-Math.clz32(u&-u);x|=rows[j];u&=u-1}if(x!==W){ok=false;break}}if(!ok)continue;
 for(let q=0;q<j;q++){const de=cnt[q]+pc(L[q])+(m>>q&1);if(de>8||de+k-i-1<k){ok=false;break}}if(!ok)continue;
 rows.push(m);for(let q=0;q<j;q++)cnt[q]+=m>>q&1;search(i+1,num,autos.filter(act=>act[m]===m));for(let q=0;q<j;q++)cnt[q]-=m>>q&1;rows.pop()
 }}
 search(0,0,jAuto);return {sol,nodes}
}
function independentlyFindLinks(){const keys=new Set,parts=[];
 for(let k=0;k<=3;k++){const j=9-k,co=smallTemplates(j,3,4);let leaves=0,matched=0;
 for(const c of co){const L=fromKey(c,j),tot=15-k-edgeCount(L,(1<<j)-1),opt=[];for(let m=0;m<1<<j;m++)if(pc(m)+1>=k&&pc(m)+1<=4&&clique(L,m,false))opt.push(m);
  const rows=[];function fill(t,start,sum){if(t===k){leaves++;if(sum!==tot)return;const g=Array(10).fill(0);g[0]=(1<<(k+1))-2;
   for(let a=0;a<k;a++)g[a+1]=1|(rows[a]<<(k+1));for(let u=0;u<j;u++){const p=k+1+u;g[p]=L[u]<<(k+1);for(let a=0;a<k;a++)if(rows[a]>>u&1)g[p]|=1<<(a+1)}
   if(g.some(m=>pc(m)<k||pc(m)>4)||!good(g,3,5))return;matched++;keys.add(canonical(g));return}
   for(let i=start;i<opt.length;i++){const m=opt[i],z=sum+pc(m);if(z>tot||z+3*(k-t-1)<tot)continue;rows.push(m);fill(t+1,i,z);rows.pop()}}
  fill(0,0,0)
 }parts.push([k,co.length,leaves,matched])}
 return {keys:[...keys].sort(),parts}
}function graph6(s,n){let out=String.fromCharCode(n+63);for(let i=0;i<s.length;i+=6)out+=String.fromCharCode(63+parseInt(s.slice(i,i+6).padEnd(6,'0'),2));return out}
const fs = require('fs');
const path = require('path');
const assert = require('assert/strict');
function checkCatalogue(keys, n, filename) {
  const all = [...keys].sort().map(key => graph6(key,n)).join('\n')+'\n';
  assert.equal(all, fs.readFileSync(path.join(__dirname,filename),'utf8'));
}
const links = standaloneTemplates();
const independent = independentlyFindLinks();
assert.deepEqual(links.templates, independent.keys);
checkCatalogue(links.templates,10,'neighborhood-10.g6');
const allAnti = new Set();
const pivotCounts = [];
for (const k of [4,5]) {
  const j = 12-k;
  const A = smallTemplates(k,3,4), B = smallTemplates(j,4,3);
  const subset = new Set();
  for (const a of A) {
    const left = fromKey(a,k);
    for (const b of B) {
      const right = fromKey(b,j);
      glueAnti(k,left,right,35,rows => {
        subset.add(canonical(allRows(k,left,right,rows)));
      });
    }
  }
  pivotCounts.push(subset.size);
  for (const key of subset) allAnti.add(key);
}
assert.deepEqual(pivotCounts,[4611,1728]);
checkCatalogue(allAnti,13,'antineighborhood-13.g6');
console.log(JSON.stringify({links:links.templates.length,antineighborhoods:allAnti.size,pivotCounts}));
