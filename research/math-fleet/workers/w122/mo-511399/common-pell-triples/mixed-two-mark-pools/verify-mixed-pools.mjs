import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import {field} from '../../projective-grids/nine-unrestricted-fibers.mjs';
import {congruenceLines} from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
function replacementPool(heights, original, bound, modules, companions) {
 const {root, factor}=modules('complete-three-fibers.mjs'), {field}=modules('nine-unrestricted-fibers.mjs');
 const {congruenceLines}=modules('balanced-pell-orbits.mjs');
 const kernel=n=>factor(n).reduce((s,[p,e])=>e%2?s*BigInt(p):s,1n);
 const D=heights.map(h=>{
   const n=1n+BigInt(original)*BigInt(h);
   if(n<=BigInt(Number.MAX_SAFE_INTEGER))return kernel(Number(n));
   const pair=companions.map(a=>1n+BigInt(a)*BigInt(h));
   if(pair.some(v=>v>BigInt(Number.MAX_SAFE_INTEGER)))throw Error('Source multiplier unsupported');
   const d=field(kernel(Number(pair[0])),kernel(Number(pair[1]))),s=root(n/d);
   if(s*s*d!==n)throw Error('Complementary square class');return d;
 });
 return classPool(heights,D,bound,modules);
}

function classPool(heights, D, bound, modules) {
 const {root, factor}=modules('complete-three-fibers.mjs'), {field}=modules('nine-unrestricted-fibers.mjs');
 const {congruenceLines}=modules('balanced-pell-orbits.mjs');
 const kernel=n=>factor(n).reduce((s,[p,e])=>e%2?s*BigInt(p):s,1n);
 const [a,b]=heights.map(BigInt),k=b-a,den=2n*a*b,limit=den*bound+a+b;
 const rad=field(field(kernel(Number(a)),kernel(Number(b))),field(...D)),values=new Set();
 function accept(H){const n=H-a-b;if(n<=0n||n%den)return;const v=n/den;
   if(v>bound)return;
   if([a,b].every((h,i)=>{const f=1n+h*v;if(f%D[i])return false;return root(f/D[i])**2n===f/D[i];}))values.add(v);}
 if(rad===1n){
   const divisors=factor(Number(k)).reduce((set,[p,e])=>set.flatMap(n=>Array.from({length:2*e+1},(_,i)=>n*BigInt(p)**BigInt(i))),[1n]);
   for(const u of divisors){const v=k*k/u;if(u>v||(u+v)%2n)continue;accept((u+v)/2n);}
 }else{
   const s=root(rad),Vmax=root((limit*limit-k*k)/rad);
   for(const [m,z]of congruenceLines(rad,k)){const g=k/root(m),Cmax=Vmax/g;
     let p=-z,q=m,A=1n,B=0n,C=0n,E=1n;
     for(;;){const numerator=p+s+(q<0n?1n:0n);let t=numerator/q;
       if(numerator%q!==0n&&(numerator<0n)!==(q<0n))t--;
       [A,B]=[t*A+B,A];[C,E]=[t*C+E,C];if(C>Cmax)break;
       const H=g*(m*A+z*C),V=g*C;
       if(C>0n&&H>0n&&H<=limit&&H*H-rad*V*V===k*k)accept(H);
       p=t*q-p;q=(rad-p*p)/q;
     }
   }
 }
 return [...values].sort((x,y)=>x<y?-1:1).map(String);
}

function normalizedPools(rows){
 const out=[],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 for(const row of rows){const group=new Map(),P=row.pool.map(a=>a.map(BigInt));
   for(const a of P[0])for(const b of P[1]){if(a===b)continue;const f=gcd(a,b);if(f===1n)continue;
    for(const c of P[2]){if(a===c||b===c)continue;const g=gcd(f,c);if(g<=1n)continue;
     let s=group.get(g);if(!s){s=[new Set(),new Set(),new Set()];group.set(g,s);}
     s[0].add(String(a/g));s[1].add(String(b/g));s[2].add(String(c/g));}}
   for(const [g,s]of group)out.push({abc:row.abc,H:row.H.map(v=>String(BigInt(v)*g)),pool:s.map(a=>[...a]),scale:String(g)});
 }return out;}

function jointSetup(heights){
 const primes=[];for(let p=1009;primes.length<80;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)primes.push(p);}
 const tables=primes.map(p=>{const S=new Uint8Array(p);for(let a=1;a<p;a++)S[a*a%p]=1;return S;});
 const X=[...new Set(heights.map(String))].map(BigInt).sort((a,b)=>a<b?-1:1);
 const residues=primes.map(p=>Uint16Array.from(X.map(x=>Number(x%BigInt(p)))));
 return{primes,tables,X,residues};
}
function jointScan(row,setup,primitive=false){
 const {primes,tables,X,residues}=setup;
 const all=[...new Set(row.pool.flat())].map(BigInt),index=new Map(all.map((v,i)=>[String(v),i]));
 const sets=row.pool.map(v=>v.map(a=>index.get(a))).sort((a,b)=>a.length-b.length);
 const mods=primes.map(p=>Uint16Array.from(all.map(a=>Number(a%BigInt(p)))));
 const codes=new Uint32Array(all.length),sign=new Uint8Array(all.length),bySignature=new Map(),results=new Map();
 const known=new Set(row.H.map(String));let triplesTested=0,survivors=0,exact=0;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
 for(let xi=0;xi<X.length;xi++){
  const x=X[xi];if(known.has(String(x)))continue;
  codes.fill(0);let accepted=0;
  for(let y=0;y<primes.length&&accepted<22;y++){
   const p=primes[y],r=residues[y][xi],a=mods[y],T=tables[y];let good=true;
   for(let i=0;i<a.length;i++){const v=(1+a[i]*r)%p;if(v===0){good=false;break;}sign[i]=1-T[v];}
   if(!good)continue;for(let i=0;i<codes.length;i++)codes[i]|=sign[i]<<accepted;accepted++;
  }
  if(accepted===0)throw Error('empty signature');
  bySignature.clear();
  for(const k of sets[2]){const v=codes[k],bucket=bySignature.get(v);if(bucket)bucket.push(k);else bySignature.set(v,[k]);}
  for(const i of sets[0])for(const j of sets[1]){
   if(i===j)continue;triplesTested++;
   const list=bySignature.get(codes[i]^codes[j]);if(!list)continue;
   for(const k of list){if(i===k||j===k)continue;survivors++;
    const raw=[all[i],all[j],all[k]].sort((a,b)=>a<b?-1:1);
    if(primitive && raw.reduce(gcd)!==1n)continue;
    const n=raw.reduce((v,a)=>v*(1n+a*x),1n),root=sqrt(n);if(root*root!==n)continue;exact++;
    const g=raw.reduce(gcd),abc=raw.map(a=>String(a/g)),key=abc.join();
    let saved=results.get(key);if(!saved){saved={abc,marks:new Map()};results.set(key,saved);}
    saved.marks.set(String(x*g),String(root));
    for(const h of row.H){const t=BigInt(h),z=raw.reduce((v,a)=>v*(1n+t*a),1n),r=sqrt(z);if(r*r!==z)throw Error('prescribed pair');saved.marks.set(String(t*g),String(r));}
   }
  }
 }
 return{abc:row.abc,H:row.H,heights:X.length,pairs:triplesTested,survivors,exact,
  hits:[...results.values()].map(v=>({abc:v.abc,marks:[...v.marks].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)}))};
}

function inheritedBucket(rows, searched, bucket) {
 const merged=new Map(), gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 let choices=0;
 for(const r of rows){const pools=r.pool.map(v=>v.map(BigInt)),heights=r.H.map(BigInt);
  for(const a of pools[0])for(const b of pools[1]){
   if(a===b)continue;const ab=gcd(a,b);
   for(const c of pools[2]){if(a===c||b===c)continue;
    const g=gcd(ab,c),a0=a/g,b0=b/g,c0=c/g;
    if(Number((a0+b0+c0)%17n)!==bucket)continue;choices++;
    const key=[a0,b0,c0].sort((x,y)=>x<y?-1:1).join(',');
    const A=String(heights[0]*g),B=String(heights[1]*g);
    let v=merged.get(key);
    if(!v)merged.set(key,[A,B]);else {if(!v.includes(A))v.push(A);if(!v.includes(B))v.push(B);}
   }
  }
 }
 for(const {abc,marks} of searched){const key=abc.join(',');if(!merged.has(key))continue;const v=merged.get(key);for(const [x]of marks)if(!v.includes(x))v.push(x);}
 const counts={},strong=[];
 for(const [key,X]of merged){const n=X.length;counts[n]=(counts[n]||0)+1;if(n<3)continue;const abc=key.split(',').map(BigInt);
  const marks=X.map(BigInt).sort((a,b)=>a<b?-1:1).map(x=>{const z=abc.reduce((v,a)=>v*(1n+a*x),1n);let r=1n<<BigInt(Math.ceil(z.toString(2).length/2));while(true){const y=(r+z/r)/2n;if(y>=r)break;r=y;}if(r*r!==z)throw Error('Merged ordinate');return[String(x),String(r)];});
  strong.push({abc:abc.map(String),marks});
 }
 strong.sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
 return{bucket,choices,count:merged.size,counts,strong};
}

function runPoolSearch(sources,extra,modules) {
 const rows=[], bound=10n**50n;
 for(const {abc,marks} of sources) {
  const a=abc.map(Number),x=marks.map(Number);
  if(a.some((v,i)=>!Number.isSafeInteger(v)||String(v)!==String(abc[i]))||x.some((v,i)=>!Number.isSafeInteger(v)||String(v)!==String(marks[i])))throw Error('Nonintegral source data');
  for(let i=0;i<x.length;i++)for(let j=i+1;j<x.length;j++){
   const H=[x[i],x[j]],pool=a.map((k,n)=>replacementPool(H,k,bound,modules,a.filter((_,m)=>m!==n)));
   if(!pool.every((s,n)=>s.includes(String(a[n]))))throw Error('Missing source coefficient');
   rows.push({abc:a,H,pool});
  }
 }
 const setups=jointSetup([...Array.from({length:4096},(_,i)=>String(i+1)),...extra]);
 const normalized=normalizedPools(rows),scan=rows.map(r=>jointScan(r,setups)),norm=normalized.map(r=>jointScan(r,setups,true));
 const settled=[...scan,...norm].flatMap(r=>r.hits),shards=Array.from({length:17},(_,i)=>inheritedBucket(rows,settled,i));
 const counts={},positive=[];
 for(const r of shards){for(const [n,v]of Object.entries(r.counts))counts[n]=(counts[n]||0)+v;positive.push(...r.strong);}
 positive.sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
 const sum=(arr,f)=>arr.reduce((n,x)=>n+f(x),0);
 const lens=r=>r.pool.reduce((n,v)=>n*v.length,1);
 return {sourceCount:sources.length,pairCount:rows.length,coefficientBound:String(bound),rawOrdered:sum(rows,lens),distinctCoefficientChoices:sum(shards,v=>v.choices),normalizedGroups:normalized.length,normalizedCartesian:sum(normalized,lens),sourceHeights:[...new Set(extra)].length,testedHeightUnion:setups.X.length,rawPairTests:sum(scan,r=>r.pairs),rawSurvivors:sum(scan,r=>r.survivors),rawSquares:sum(scan,r=>r.exact),normalizedPairTests:sum(norm,r=>r.pairs),normalizedSurvivors:sum(norm,r=>r.survivors),normalizedSquares:sum(norm,r=>r.exact),primitive:sum(shards,r=>r.count),counts,positive};
}
export {runPoolSearch, replacementPool, classPool, normalizedPools, jointSetup, jointScan, inheritedBucket};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const modules=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':{field},'balanced-pell-orbits.mjs':{congruenceLines}}[name]);
 const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
 const receipt=await read('./five-source-search.json'),known=(await read('../all-five-twist-pools/twist-inputs.json')).shapes;
 const source=await read('../../pell-secant-orbits/source-models.json'),extra=[...new Set(source.flatMap(r=>r.marks))];
 const covers=await read('./alternative-fibers.json'),mode=process.argv[2]||'search';
 if(mode==='search')assert.deepEqual(runPoolSearch(known,extra,modules),receipt);
 else if(mode==='fibers')for(const f of covers)assert.deepEqual(genericCover(f.abc),f);
 else throw Error('Use search or fibers');
 const original=new Set(known.map(r=>r.abc.join(','))),wide=await read('./wide-fiber.json');
 const alt=receipt.positive.filter(r=>!original.has(r.abc.join(',')));
 assert.equal(alt.length,covers.length+1);
 for(const r of alt){const f=covers.find(v=>v.abc.join(',')===r.abc.join(','));if(f)assert.deepEqual(f.marks,r.marks);
  else {assert.equal(r.abc.join(','),wide.abc.join(','));assert.deepEqual(r.marks.map(v=>v[0]),[...new Set(wide.runs.flatMap(v=>v.solutions))].map(BigInt).sort((a,b)=>a<b?-1:1).map(String));}}
 console.log(JSON.stringify({primitive:receipt.primitive,distribution:receipt.counts,ordinaryComplete:covers.length,wideComplete:1}));
}
