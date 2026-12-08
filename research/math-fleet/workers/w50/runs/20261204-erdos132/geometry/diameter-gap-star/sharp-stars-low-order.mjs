import { pathToFileURL } from 'node:url';
import { PP, differences, minus, one, rows, scale, times, trim } from './sharp-stars-generic-rank.mjs';

// Exact integer polynomial remainders, fraction-free Sylvester determinants,
// Sturm variations, and outward-rounded dyadic distance intervals.
const agcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r}return a};
function primitive(a){const g=a.reduce(agcd,0n);if(!g)return [];const h=a.at(-1)<0n?-g:g;return a.map(v=>v/h)}
function zrem(a,b){let r=a.slice();while(r.length>=b.length){let i=r.length-b.length;let lead=r.at(-1),den=b.at(-1),h=agcd(lead,den);lead/=h;den/=h;r=minus(scale(r,den),Array(i).fill(0n).concat(scale(b,lead)));r=primitive(r)}return r}
function zgcd(a,b){a=primitive(a);b=primitive(b);while(b.length){const t=zrem(a,b);a=b;b=t}return a}
function exactDiv(a,b){if(!a.length)return [];const q=[];let r=a;while(r.length>=b.length){const at=r.length-b.length;if(r.at(-1)%b.at(-1)!==0n)throw Error('nonexact leading');const x=r.at(-1)/b.at(-1);q[at]=x;r=minus(r,Array(at).fill(0n).concat(scale(b,x)))}if(r.length)throw Error('nonexact remainder');return Array.from({length:q.length},(_,i)=>q[i]||0n)}
function sylvester(f,g){const n=f.length-1,m=g.length-1;if(n===0)return powZ(f[0],m);if(m===0)return powZ(g[0],n);const size=m+n,rows=[];for(const [p,reps] of [[f,m],[g,n]])for(let j=0;j<reps;j++){const row=Array.from({length:size},()=>[]);for(let i=0;i<p.length;i++)row[i+j]=p[i];rows.push(row)}
 let prev=one,sgn=1;
 for(let k=0;k<size-1;k++){let sw=k;while(sw<size&&!rows[sw][k].length)sw++;if(sw===size)return [];if(sw!==k){[rows[k],rows[sw]]=[rows[sw],rows[k]];sgn*=-1}for(let i=k+1;i<size;i++)for(let j=k+1;j<size;j++)rows[i][j]=exactDiv(minus(times(rows[k][k],rows[i][j]),times(rows[i][k],rows[k][j])),prev);prev=rows[k][k]}
 return scale(rows[size-1][size-1],sgn)}
function powZ(a,j){let v=one;for(let i=0;i<j;i++)v=times(v,a);return v}
const permittedRows=new Set(['xu','uv','bc','mc','bx','mx','bu','mu','bv','mv']);
const comparisons=differences.filter(e=>permittedRows.has(rows[e.i].name)&&permittedRows.has(rows[e.j].name)&&!(e.i===5&&e.j===3)).map(e=>{
 if(e.p.some(c=>c[1].length))throw Error('irrational coefficient');const raw=e.p.map(c=>c[0]);const content=raw.reduce(zgcd,[]);return {i:e.i,j:e.j,content,f:raw.map(c=>exactDiv(c,content))};
});
const unscale=a=>{const d=a.reduce(agcd,0n);return d?a.map(v=>v/d):[]};
function signedRem(a,b){let r=a;while(r.length>=b.length){const j=r.length-b.length;let lc=r.at(-1),bc=b.at(-1),g=agcd(lc,bc);if(bc<0n)g=-g;r=unscale(minus(scale(r,bc/g),Array(j).fill(0n).concat(scale(b,lc/g))))}return r}
const deriv=p=>trim(p.slice(1).map((v,i)=>v*BigInt(i+1)));
function sturm(p){if(p.length<2)return [p];let a=unscale(p),b=unscale(deriv(a));const rows=[a,b];while(b.length){const r=scale(signedRem(a,b),-1);if(!r.length)break;rows.push(r);a=b;b=r;}return rows}
const evsign=(p,x,y)=>{let v=0n,pow=1n;for(let i=p.length-1;i>=0;i--){v=x*v+p[i]*pow;pow*=y}return v>0n?1:v<0n?-1:0};
function variation(p,x,y){let last=0,r=0;for(const z of p){const s=evsign(z,x,y);if(s){if(last&&last!==s)r++;last=s}}return r}
const edgesK=[[0n,1n],[-1n,3n],[1n,3n],[1n,0n,-18n,0n,9n],[1n,0n,3n],[3n,0n,-3n]];
function strip(p){p=primitive(p);for(const q of edgesK){for(;;){const g=zgcd(p,q);if(g.length<2)break;p=primitive(exactDiv(p,g))}}return p}
const inside=p=>{p=strip(p);if(p.length<2)return 0;const r=sturm(p);return variation(r,23n,100n)-variation(r,1n,3n)};
const resultants=[],zeros=[];
for(let i=0;i<comparisons.length;i++){
 const r=[];resultants.push(r);
 for(let j=0;j<i;j++){
  const a=comparisons[i].f,b=comparisons[j].f;
  if(a.length===1||b.length===1){r[j]=one;continue}
  const p=primitive(sylvester(a,b));
  if(!p.length){r[j]=null;zeros.push([i,j]);continue}
  const v=strip(p);r[j]=inside(v)?v:one;
 }
}
function survivors(resultants,edgesCount){
 const get=(i,j)=>resultants[Math.max(i,j)][Math.min(i,j)];
 let counts={forest:0,trivial:0,poly:0,allzero:0},candidate=new Map(),zsets=[];
 function step(chosen,start,par,shared){
  if(chosen.length===edgesCount){counts.forest++;if(shared===null){counts.allzero++;zsets.push(chosen);return}if(shared.length<=1)return;counts.poly++;const key=shared.join(',');if(!candidate.has(key))candidate.set(key,[]);candidate.get(key).push(chosen);return}
  for(let i=start;i<=comparisons.length-(edgesCount-chosen.length);i++){
   const c=comparisons[i],root=(p,x)=>p[x]===x?x:root(p,p[x]),u=root(par,c.i),v=root(par,c.j);
   if(u===v)continue;let cur=shared;
   for(const j of chosen){const r=get(i,j);if(r===null)continue;if(r.length<=1){cur=one;break}cur=cur===null?r:zgcd(cur,r);if(cur.length<=1)break}
   if(cur!==null&&cur.length<=1){counts.trivial++;continue}
   const pp=par.slice();pp[u]=v;step([...chosen,i],i+1,pp,cur);
  }
 }
 step([],0,rows.map((_,i)=>i),null);
 return {counts,zsets,polys:[...candidate.entries()].map(([p,sets])=>({p,sets,roots:inside(p.split(',').map(BigInt))})).filter(z=>z.roots)};
}
const labelsByIndex=comparisons.map(t=>[rows[t.i].name,rows[t.j].name]);
const fixed=[['xu','uv'],['bv','bx'],['bx','bu'],['mv','mx'],['mx','mu'],['xu','bx'],['xu','mx'],['uv','bu'],['uv','mu'],['uv','bc'],['uv','mc']];
const lowOrder=[['bc','mc'],['mx','bx'],['mu','bu'],['mv','bv']];
function contradictory(edges,strict){
 const par={};function root(x){if(!par[x])par[x]=x;return par[x]===x?x:root(par[x]);}
 for(const [a,b]of edges)par[root(a)]=root(b);
 const graph={};for(const [u,v] of strict)(graph[root(u)]??=new Set()).add(root(v));
 let changed=true;while(changed){changed=false;for(const x of Object.keys(graph))for(const y of graph[x])for(const z of graph[y]||[])if(!graph[x].has(z)){graph[x].add(z);changed=true;}}
 return Object.keys(graph).some(x=>graph[x].has(x));
}
function actualLists(res){
 return res.polys.map(z=>({...z,sets:z.sets.filter(w=>{
  const eq=w.map(i=>labelsByIndex[i]);return !contradictory(eq,fixed.concat(lowOrder))||!contradictory(eq,fixed.concat(lowOrder.map(([a,b])=>[b,a])));
 })})).filter(z=>z.sets.length);
}
const SCALE=1n<<72n;
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-floor(-a,b);
const ic=n=>[BigInt(n)*SCALE,BigInt(n)*SCALE],iAdd=(a,b)=>[a[0]+b[0],a[1]+b[1]],iSub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function iMul(a,b){const z=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]],mn=z.reduce((x,y)=>x<y?x:y),mx=z.reduce((x,y)=>x>y?x:y);return [floor(mn,SCALE),ceil(mx,SCALE)]}
function iDiv(a,b){if(b[0]<=0n)throw Error('nonpositive denominator');const z=[floor(a[0]*SCALE,b[0]),floor(a[0]*SCALE,b[1]),ceil(a[1]*SCALE,b[0]),ceil(a[1]*SCALE,b[1])];return [z.reduce((x,y)=>x<y?x:y),z.reduce((x,y)=>x>y?x:y)]}
function squareRoot(n){if(n<2n)return n;let x=n,y=(x+1n)/2n;while(y<x){x=y;y=(x+n/x)/2n}return x}
function iPoly(coeff,x){let p=ic(0);for(let i=coeff.length-1;i>=0;i--)p=iAdd(iMul(p,x),coeff[i]);return p}
const iEval=(p,x)=>iPoly(p.map(ic),x);
function rootBox(raw){
 const p=strip(raw);const seq=sturm(p);let lo=floor(23n*SCALE,100n),hi=ceil(SCALE,3n);
 if(variation(seq,lo,SCALE)-variation(seq,hi,SCALE)!==1)throw Error('not one real candidate');
 for(let i=0;i<57;i++){const mid=(lo+hi)/2n;if(evsign(p,mid,SCALE)===0)return [mid,mid];if(variation(seq,lo,SCALE)-variation(seq,mid,SCALE)===1)hi=mid;else lo=mid}
 return [lo,hi];
}
function verifyCandidate(candidate,required){
 const kI=rootBox(candidate.p.split(',').map(BigInt)), ss=iEval(PP,kI);if(ss[0]<=0n)throw Error('radical ambiguity');
 const sI=[squareRoot(ss[0]*SCALE),squareRoot(ss[1]*SCALE)+1n];
 const ext=([a,b])=>iAdd(iEval(a,kI),iMul(sI,iEval(b,kI)));
 const vals=rows.map(r=>({n:r.n.map(ext),d:r.d.map(ext)}));
 const f=comparisons.map(q=>q.f.map(v=>iEval(v,kI)));
 let total=0,rank=0,pruned=0,deepest=0,unresolved=[];
 for(const tuple of candidate.sets){
  const stack=[[0,0n,ceil(SCALE,3n)]];
  while(stack.length){
   const [depth,lo,hi]=stack.pop(),T=[lo,hi];deepest=Math.max(deepest,depth);
   if(tuple.some(j=>{const x=iPoly(f[j],T);return x[0]>0n||x[1]<0n})){pruned++;continue}
   const ranges=vals.map(q=>iDiv(iPoly(q.n,T),iPoly(q.d,T))).sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let count=0,last=null;
   for(const [low,high] of ranges){if(last===null||low>last){count++;last=high}}
   if(count>=required){rank++;continue}
   if(depth>=43){unresolved.push([tuple,Number(lo)/Number(SCALE),count]);continue}
   const m=(lo+hi)/2n;stack.push([depth+1,lo,m],[depth+1,m,hi]);
  }
 }
 return {rootBox:kI.map(String),tuples:candidate.sets.length,pruned,rank,deepest,unresolved};
}

for(const q of comparisons)if(inside(q.content))throw Error('content vanishes at a possible parameter');
const result={comparisonCount:comparisons.length,resultantCount:comparisons.length*(comparisons.length-1)/2,identicallyZero:zeros.length};
for(const n of [4,3]){
 const sets=survivors(resultants,n);
 if(sets.zsets.length)throw Error('unrestricted parameter escaped the finite reduction');
 const physical=actualLists(sets);
 const records=physical.map(c=>({polynomial:c.p,tests:verifyCandidate(c,10)}));
 if(records.some(r=>r.tests.unresolved.length))throw Error('unresolved distance cell');
 result['forest'+n]={resultantClasses:sets.polys.length,forestsBeforeOrder:sets.polys.reduce((a,c)=>a+c.sets.length,0),
   classesAfterOrder:physical.length,records};
}
result.parameterBoxDenominator=String(SCALE);
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(result,null,2));
}
export { SCALE, actualLists, ceil, comparisons, contradictory, deriv, evsign, exactDiv, floor, iAdd, iDiv, iEval, iMul, iPoly, iSub, ic, inside, labelsByIndex, permittedRows, primitive, resultants, squareRoot, strip, sturm, survivors, sylvester, variation, zgcd };
