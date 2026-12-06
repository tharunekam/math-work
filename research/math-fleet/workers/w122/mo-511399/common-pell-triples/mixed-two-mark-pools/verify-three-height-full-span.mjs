import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as single from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
function tripleClasses(sources,M){
 const {root,factor,powmod,inv,mod}=M('complete-three-fibers.mjs'),{field}=M('nine-unrestricted-fibers.mjs');
 const max=BigInt(Number.MAX_SAFE_INTEGER),kernel=x=>factor(Number(x)).reduce((a,[p,e])=>e%2?a*BigInt(p):a,1n),rows=[];
 const small=[64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169];
 const cache=new Map();
 for(const {abc,marks} of sources){const A=abc.map(BigInt),H=marks.map(BigInt),nonzero=H.map(h=>A.map(a=>1n+a*h));
  const ds=nonzero.map(z=>{const k=z.map(v=>v<=max?kernel(v):null);for(let i=0;i<3;i++)if(k[i]===null){k[i]=field(k[(i+1)%3],k[(i+2)%3]);}if(k.some((d,i)=>root(z[i]/d)**2n*d!==z[i])||field(k[0],k[1])!==k[2])throw Error('Bad source kernel');return k;});
  for(let k=2;k<H.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
    const idx=[i,j,k],B=idx.map(i=>H[i]),space=idx.map(t=>[...new Set([1n,...ds[t]])]);
    const nat=new Set(A.map((_,a)=>idx.map(t=>String(ds[t][a])).join(',')));
    const main={abc:abc.map(String),H:B.map(Number),classes:[],eliminated:[],total:0};
    const primes=new Set();for(const n of [...B,...[B[1]-B[0],B[2]-B[0],B[2]-B[1]],...idx.flatMap(t=>nonzero[t].filter(n=>n<=max))])for(const [p]of factor(Number(n)))if(p>2)primes.add(BigInt(p));
    const pair=[[0,1],[0,2],[1,2]];
    function ob(D){for(const p of primes){let x=null;
     for(let h=0;h<3;h++){
      if(B[h]%p===0n&&(D[h]%p===0n||powmod(D[h]%p,(p-1n)/2n,p)!==1n))return String(p);
      if(D[h]%p===0n){if(B[h]%p===0n)return String(p);const f=mod(-inv(B[h]%p,p),p);if(x!==null&&x!==f)return String(p);x=f;}}
     for(const [l,r]of pair)if(B[l]%p===B[r]%p&&B[l]%p!==0n&&powmod(D[l]*D[r]%p,(p-1n)/2n,p)===p-1n){const z=mod(-inv(B[l]%p,p),p);if(x!==null&&x!==z)return String(p);x=z;}
     if(x!==null&&B.some((h,t)=>{const v=(1n+h*x)%p;return v!==0n&&(D[t]%p===0n||powmod(v*D[t]%p,(p-1n)/2n,p)!==1n);}))return String(p);}
     for(const m of small){const p=BigInt(m),tables=D.map(d=>{const n=Number(d%p),key=m+','+n;if(!cache.has(key)){const t=new Uint8Array(m);for(let y=0;y<m;y++)t[n*y*y%m]=1;cache.set(key,t);}return cache.get(key);}),R=B.map(h=>Number(h%p));let yes=false;for(let x=0;x<m&&!yes;x++)yes=R.every((h,t)=>tables[t][(1+h*x)%m]);if(!yes)return String(m);}
     return null;}
    for(const a of space[0])for(const b of space[1])for(const c of space[2]){main.total++;const D=[a,b,c],key=D.join(','),o=ob(D),f={ds:D.map(String),native:nat.has(key)};if(o)main.eliminated.push({...f,modulus:o});else main.classes.push(f);}
    rows.push(main);
  }
 }
 return rows;}

function newFields(groups,M){
 const {factor}=M('complete-three-fibers.mjs'),{field,period}=M('nine-unrestricted-fibers.mjs'),cache=new Map(),pairs=[[0,1],[0,2],[1,2]],out=[];
 const kernel=v=>factor(v).reduce((z,[p,e])=>e%2?z*BigInt(p):z,1n);
 for(const g of groups){const K=g.H.map(kernel);
  for(const c of g.classes.filter(r=>!r.native)){const ds=c.ds.map(BigInt),D=pairs.map(([i,j])=>field(field(K[i],K[j]),field(ds[i],ds[j])));
   const per=D.map(d=>{const key=String(d);if(!cache.has(key))cache.set(key,period(d,3000));const k=cache.get(key);return Number.isFinite(k)?k:1e12;});
   if(!D.includes(1n)&&Math.min(...per)>=1e12)throw Error('No usable initial field');
   out.push({abc:g.abc,X:g.H,ds:c.ds,D:D.map(String),per});}
 }return out;}

function solveCharacterClass(row,M){
 const {solve,checkAll}=M('complete-three-fibers.mjs'),{balancedOrbits}=M('balanced-pell-orbits.mjs'),{firstSieve}=M('single-orbit-exponent-sieve.mjs');
 const {X:H,ds,D,per}=row;
 if(D.includes('1')){const z=solve(H,ds,true);checkAll(H,[z],[ds]);return {method:'split',solutions:z.sol};}
 const omitted=per.indexOf(Math.max(...per)),center=[2,1,0][omitted],order=[center,...[0,1,2].filter(k=>k!==center)],P=[[0,1],[0,2],[1,2]],hh=order.map(i=>H[i]),dd=order.map(i=>ds[i]);
 if([...per].sort((a,b)=>a-b)[1]<=500&&2n*BigInt(hh[1])*BigInt(hh[2])!==BigInt(hh[0])*(BigInt(hh[1])+BigInt(hh[2]))){
  const cost=P.reduce((n,[j,k],i)=>i===omitted?n:n*balancedOrbits(BigInt(D[i]),BigInt(Math.abs(H[j]-H[k]))).rs.length,1);
  if(cost<=400){try{const z=solve(hh,dd,true),v=checkAll(hh,[z],[dd]);return {method:'paired',order,checks:v.pairs,solutions:z.sol};}catch(e){if(!String(e).includes('inconclusive precision'))throw e;}}
 }
 let result;try{result=firstSieve(row,251,15,200000,balancedOrbits);}
 catch(e){if(!String(e).includes('has not reached'))throw e;result=firstSieve(row,65000,850,200000,balancedOrbits);}
 return {method:'single',orbits:result.orbits,stage:result.at,checks:result.work,solutions:result.solutions};
}

function joinCoefficientClasses(groups,records,extra,root){
 const native=new Map();for(let i=0;i<records.length;i++)for(const row of records[i]){const key=[i,row.H.join(','),row.ds.join(',')].join('|'),sol=[...new Set(row.solutions)].sort();if(native.has(key)&&native.get(key).join(',')!==sol.join(','))throw Error('Inconsistent native class');native.set(key,sol);}
 const winners=[],res=[];let cursor=0,cls=0,rejected=0,nativeCount=0,poolChoices=0,accepted=0;
 for(const [idx,group]of groups.entries()){const index=Math.floor(idx/10),H=group.H,original=group.abc,pool=new Set;cls+=group.total;rejected+=group.eliminated.length;
  for(const row of group.classes){let vals;if(row.native){nativeCount++;vals=native.get([index,H.join(','),row.ds.join(',')].join('|'));if(!vals)throw Error('Missing native class');}
   else{const rr=extra[cursor++];if(rr.abc.join(',')!==original.join(',')||rr.H.join(',')!==H.join(',')||rr.ds.join(',')!==row.ds.join(','))throw Error('Class order mismatch');vals=rr.run.solutions;}
   for(const z of vals){if(!H.every((h,i)=>{const v=1n+BigInt(h)*BigInt(z),d=BigInt(row.ds[i]);return root(v/d)**2n*d===v;}))throw Error('Wrong coefficient');pool.add(z);}
  }
  const A=[...pool].map(BigInt).sort((a,b)=>a<b?-1:1),found=[];
  for(let k=2;k<A.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){poolChoices++;const v=[A[i],A[j],A[k]];
   if(!H.every(h=>{const n=v.reduce((s,a)=>s*(1n+a*BigInt(h)),1n);return root(n)**2n===n;}))continue;accepted++;
   const t=v.map(String);found.push(t);if(t.join(',')!==original.join(','))winners.push({source:original,H,abc:t});}
  if(!found.some(v=>v.join(',')===original.join(',')))throw Error('Missing original');res.push({source:original,H,total:group.total,local:group.classes.length,values:A.map(String),accepted:found});
 }
 if(cursor!==extra.length||native.size!==nativeCount)throw Error('Unconsumed class');
 return {groups:groups.length,classes:cls,localExclusions:rejected,survivingNative:nativeCount,survivingNew:extra.length,coefficientTriples:poolChoices,accepted,winners,rows:res};
}

export {solveCharacterClass};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
const source=(await read('../all-five-twist-pools/twist-inputs.json')).shapes;
const native=await read('../prescribed-height-factors/three-of-five-classes.json'),receipt=await read('./three-height-full-span.json');
const modules=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':fields,'balanced-pell-orbits.mjs':balanced,'single-orbit-exponent-sieve.mjs':single}[name]);
const groups=tripleClasses(source,modules);
assert.ok(groups.every(g=>g.eliminated.every(c=>!c.native)));
const extra=newFields(groups,modules).map(row=>({abc:row.abc,H:row.X,ds:row.ds,D:row.D,per:row.per,run:solveCharacterClass(row,modules)}));
assert.deepEqual(extra,receipt.extra);
const out=joinCoefficientClasses(groups,native,extra,three.root);
assert.deepEqual(out,receipt.verified);
console.log(JSON.stringify({heightSets:out.groups,classes:out.classes,localExclusions:out.localExclusions,unboundedAdditionalClasses:extra.length,alternatives:out.winners}));
}
