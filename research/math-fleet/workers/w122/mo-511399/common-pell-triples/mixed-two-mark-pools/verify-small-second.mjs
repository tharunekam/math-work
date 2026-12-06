import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as single from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {solveCharacterClass} from './verify-three-height-full-span.mjs';
function localTwoSmall(low,high,H,M){
 const {factor,inv,powmod,mod}=M('complete-three-fibers.mjs'),{field}=M('nine-unrestricted-fibers.mjs');
 const sf=n=>factor(n).reduce((x,[p,e])=>e%2?x*BigInt(p):x,1n),K=Array.from({length:high+1},(_,a)=>H.map(h=>sf(1+a*h)));
 const qsmall=[64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,121,169,289,361,529],smallCache=new Map(),nums=H.map(BigInt),pairs=[];
 const square=(z,p)=>z%p===0n||powmod(z%p,(p-1n)/2n,p)===1n;
 for(let a=1;a<high;a++)for(let b=Math.max(a+1,low);b<=high;b++){
  const D=H.map((h,i)=>field(K[a][i],K[b][i])),mask=H.map((h,i)=>qsmall.map(n=>{const k=Number(D[i]%BigInt(n)),key=[h%n,k,n].join(',');if(!smallCache.has(key)){const S=new Uint8Array(n);for(let s=0;s<n;s++)S[k*s*s%n]=1;let z=0n;for(let x=0;x<n;x++)if(S[(1+h*x)%n])z|=1n<<BigInt(x);smallCache.set(key,z);}return smallCache.get(key);}));
  const allowed=(i,x,p)=>{const v=(1n+nums[i]*x)%p;return !v||(D[i]%p!==0n&&square(v*D[i],p));};
  const force=D.map((d,i)=>factor(Number(d)).filter(([s])=>s!==2).map(([s])=>{const p=BigInt(s);return [p,mod(-inv(nums[i]%p,p),p)];}));
  const compatible=(i,j)=>force[i].every(([p,x])=>allowed(j,x,p))&&force[j].every(([p,x])=>allowed(i,x,p))&&mask[i].every((v,k)=>(v&mask[j][k])!==0n);
  const common=H.map((v,i)=>H.map((h,j)=>j<=i?[]:factor(h-v).filter(([s])=>s!==2&&v%s!==0&&!square(D[i]*D[j],BigInt(s))).map(([s])=>{const p=BigInt(s);return[p,mod(-inv(nums[i]%p,p),p)];})));
  const compat=H.map((v,i)=>H.map((h,j)=>j<=i||compatible(i,j))),good=[];
  for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++)if(compat[i][j])for(let k=j+1;k<H.length;k++){if(!compat[i][k]||!compat[j][k])continue;
    if(!mask[i].every((v,t)=>(v&mask[j][t]&mask[k][t])!==0n)||!common[i][j].every(([p,x])=>allowed(k,x,p))||!common[i][k].every(([p,x])=>allowed(j,x,p))||!common[j][k].every(([p,x])=>allowed(i,x,p)))continue;
    good.push({X:[H[i],H[j],H[k]],ds:[D[i],D[j],D[k]].map(String)});}
  pairs.push({a,b,good});
 }return pairs;}

function newFields(groups,M){
 const {factor}=M('complete-three-fibers.mjs'),{field,period}=M('nine-unrestricted-fibers.mjs'),cache=new Map(),pairs=[[0,1],[0,2],[1,2]],out=[];
 const kernel=v=>factor(v).reduce((z,[p,e])=>e%2?z*BigInt(p):z,1n);
 for(const g of groups){const K=g.H.map(kernel);
  for(const c of g.classes){const ds=c.ds.map(BigInt),D=pairs.map(([i,j])=>field(field(K[i],K[j]),field(ds[i],ds[j])));
   const per=D.map(d=>{const key=String(d);if(!cache.has(key))cache.set(key,period(d,3000));const k=cache.get(key);return Number.isFinite(k)?k:1e12;});
   if(!D.includes(1n)&&Math.min(...per)>=1e12)for(let i=0;i<3;i++){const v=period(D[i],100000);if(Number.isFinite(v))per[i]=v;}
   out.push({abc:g.abc,X:g.H,ds:c.ds,D:D.map(String),per});}
 }return out;}

function solvePair(source,H,M,sha256,hard){
 const rows=newFields(source.good.map(r=>({H:r.X,abc:[source.a,source.b].map(String),classes:[{ds:r.ds}]})),M),methods={},C=new Set,history=[];
 for(const [i,row]of rows.entries()){
  if(!row.D.includes('1')&&Math.min(...row.per)>=1e12){
   const key=[source.a,source.b,...row.X].join(',');if(key!==hard.key||row.D[0]!==hard.D)throw Error('Unaccounted long field');
   const per=M('nine-unrestricted-fibers.mjs').period(BigInt(row.D[0]),1000000);if(per!==hard.period)throw Error('Long field period');row.per[0]=per;
  }
  const result=solveCharacterClass(row,M),r=result.solutions;
  methods[result.method]=(methods[result.method]??0)+1;
  for(const s of r){const c=BigInt(s);if(c<=BigInt(source.b))continue;
   if(!row.X.every((h,j)=>{const v=1n+BigInt(h)*c,d=BigInt(row.ds[j]);return M('complete-three-fibers.mjs').root(v/d)**2n*d===v;}))throw Error('Coefficient ordinate');C.add(s);}
  history.push([source.good[i].X,source.good[i].ds,result.method,result.order??null,result.orbits??null,result.stage??null,result.checks??null,r]);
 }
 return {a:source.a,b:source.b,count:rows.length,methods,classesSha256:sha256(JSON.stringify(history)),third:[...C].map(BigInt).sort((a,b)=>a<b?-1:1).map(String)};
}

const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8')),receipt=await read('./small-second-complete.json');
const H=(await read('../prescribed-height-factors/frequent-million.json')).heights.sort((a,b)=>a-b);
const M=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':fields,'balanced-pell-orbits.mjs':balanced,'single-orbit-exponent-sieve.mjs':single}[name]);
const sha=s=>createHash('sha256').update(s).digest('hex'),mode=process.argv[2]||'all';
if(mode==='second'){
 const b=Number(process.argv[3]);assert.ok(Number.isInteger(b)&&2<=b&&b<=36);
 const rows=localTwoSmall(b,b,H,M);for(const source of rows){const q=solvePair(source,H,M,sha,receipt.hard);
  assert.deepEqual(q,receipt.firstPairs.find(s=>s.a===q.a&&s.b===q.b));}
 console.log('Verified all first coefficients with second coefficient',b);
}else if(mode==='all'){
 for(let b=2;b<=36;b++){const r=spawnSync(process.execPath,[fileURLToPath(import.meta.url),'second',String(b)],{stdio:'inherit'});assert.equal(r.status,0);}
}else assert.equal(mode,'summary');
const ref=await read('../prescribed-height-factors/frequent-complete.json');
if(mode==='all')for(const f of receipt.extraFibers)assert.deepEqual(genericCover(f.abc),f);
const forms=new Map([...ref,...receipt.extraFibers].map(f=>[f.abc.join(','),f])),counts={};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const list=new Set(receipt.firstPairs.flatMap(row=>row.third.map(s=>[row.a,row.b,s].join(','))));
assert.equal(list.size,61);assert.equal(receipt.firstPairs.length,630);
for(const r of receipt.summary.full){const key=r.abc.join(',');assert.ok(list.delete(key));const A=r.abc.map(Number),g=A.reduce(gcd),f=forms.get(A.map(a=>a/g).join(','));
 const actual=f.marks.filter(([s])=>BigInt(s)%BigInt(g)===0n).map(([s,y])=>[String(BigInt(s)/BigInt(g)),y]);
 assert.deepEqual(actual,r.marks);assert.deepEqual(actual.filter(([x])=>H.includes(Number(x))).map(([x,y])=>[Number(x),y]),r.frequent);
 for(const [s,y]of r.marks)assert.equal(A.reduce((z,a)=>z*(1n+BigInt(a)*BigInt(s)),1n),BigInt(y)**2n);counts[r.marks.length]=(counts[r.marks.length]||0)+1;}
assert.equal(list.size,0);assert.deepEqual(counts,receipt.summary.counts);
console.log(JSON.stringify({pairs:receipt.firstPairs.length,unrestrictedClasses:receipt.summary.localSurvivors,completeCurves:counts}));
