import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {coordinates,localClass,parity,span,selmer} from '../five-mark-1-2-53/split-descent.mjs';
function reduceRows(rows) {
  const pivots=new Map();
  for(let x of rows){while(x){const i=31-Math.clz32(x);const y=pivots.get(i);if(!y){pivots.set(i,x);break;} x^=y;}}
  return [...pivots.entries()].sort((a,b)=>b[0]-a[0]).map(a=>a[1]);
}
function primePattern(shape,base=1){
 const bb=new Set(shape.primes);let b0=base;for(let s=2;s<=b0;s++)if(b0%s===0){bb.add(s);b0/=s;if(b0%s===0)throw Error("base must be squarefree");}const bad=[...bb].sort((a,b)=>a-b),odd=bad.filter(p=>p!==2),[P,Q]=[BigInt(shape.p)*BigInt(base),BigInt(shape.q)*BigInt(base)],labels=[-1n,...bad.map(BigInt)],n=labels.length+1;
 if(2*n>32)throw Error('bit width');
 function rows(image,cols,bits){
  const eq=[];for(let h=1;h<1<<(2*bits);h++)if(![...image].some(v=>parity(h&v))){let r=0;for(const [j,z]of cols.entries()){if(parity(h&z))r|=1<<j;if(parity(h&(z<<bits)))r|=1<<(j+n);}if(r)eq.push(r);}return eq;
 }
 function local(l,t){
  const p=BigInt(l),T=BigInt(t),roots=[0n,P*T,Q*T],sz=l===2?8:4,bits=l===2?3:2;let im=new Set([0]);
  function point(x,d){const a=coordinates(x,d,roots).map(v=>localClass(v,p));if(a[0]^a[1]^a[2])return;const z=a[0]|a[1]<<bits;if(!im.has(z))im=span([...im,z]);}
  for(const e of roots)point(e,1n);
  for(let h=0,v=1n;h<=24&&im.size<sz;h++,v*=p)for(let j=1;j<=64&&im.size<sz;j++)for(const e of roots){point(e+v*BigInt(j),1n);point(e-v*BigInt(j),1n);}
  if(l===2&&im.size<sz)for(let x=-127;x<=127;x+=2)point(BigInt(x),2n);
  if(im.size!==sz)throw Error('local order');
  return rows(im,[...labels,T].map(a=>localClass(a,p)),bits);
 }
 const L2=[1,3,5,7].map(t=>local(2,t)),lo=odd.map(l=>{let a=2;while(localClass(BigInt(a),BigInt(l))===0)a++;return [local(l,1),local(l,a)];});
 function factorMask(v){let z=v<0n?1:0;v=v<0n?-v:v;for(const [j,p] of bad.entries()){const l=BigInt(p);while(v%l===0n){v/=l;z^=1<<(j+1);}}if(v!==1n)throw Error('factor support');return z;}
 const mp=factorMask(P),mq=factorMask(Q),mr=factorMask(Q-P);
 function rank(r8,sig){
  const r4=(r8>>1)&1,chars=[r4,([3,5].includes(r8)?1:0)];const eq=[1,...L2[r8>>1]];
  for(const[j,p]of odd.entries()){const bit=sig>>j&1;eq.push(...lo[j][bit]);chars.push(bit^((p>>1&1)*r4));}
  let mask=0;for(const[i,bit]of chars.entries())mask|=bit<<i;
  const kp=parity(mask&mp),kq=parity(mask&mq),kr=parity(mask&mr);
  const g1=(2*(kp^kq))|((1|2*(r4^kp))<<2),g2=(1|2*kp)|((2*(r4^kp^kr))<<2);
  eq.push(...rows([0,g1,g2,g1^g2],[...chars.map(z=>2*z),1],2));
  return 2*n-reduceRows(eq).length-2;
 }
 return {odd,rank};
}
function primeTables(shape,base=1){
 const mod=primePattern(shape,base),rows=[];for(const r of [1,3,5,7]){
   let line='';for(let i=0;i<1<<mod.odd.length;i++)line+=mod.rank(r,i).toString(36);rows.push(line);
 }
 return {p:shape.p,q:shape.q,odd:mod.odd,rows};
}
function mixPrimeTables(tables){
 const counts=new Map;for(const t of tables)for(const p of t.odd)counts.set(p,(counts.get(p)||0)+1);
 const common=[...counts.keys()].filter(p=>counts.get(p)>1).sort((a,b)=>a-b),n=common.length,privateCount=counts.size-n,dist=Array(12).fill(0),best=[];let high=-1;
 for(let m=0;m<4;m++){
  const local=tables.map(t=>{const shared=t.odd.filter(p=>counts.get(p)>1),pos=shared.map(p=>common.indexOf(p)),z=Array.from({length:1<<shared.length},()=>({wins:0,witness:null,loss:null}));for(let b=0;b<t.rows[m].length;b++){let k=0;for(const[i,p]of shared.entries())k|=(b>>t.odd.indexOf(p)&1)<<i;if(t.rows[m][b]==='0'){z[k].wins++;z[k].witness=b;}else z[k].loss=b;}return {pos,z,total:1<<(t.odd.length-shared.length)};});
  for(let g=0;g<1<<n;g++){let poly=[1],max=0,ww=[];
   for(const o of local){let c=0;for(const[j,v]of o.pos.entries())c|=(g>>v&1)<<j;const a=o.z[c];if(a.wins)max++;ww.push(a.wins?a.witness:a.loss);const f=Array(poly.length+1).fill(0);for(let j=0;j<poly.length;j++){f[j]+=poly[j]*(o.total-a.wins);f[j+1]+=poly[j]*a.wins;}poly=f;}
   if(poly.reduce((s,v)=>s+v,0)!==2**privateCount)throw Error('weight');
   for(let j=0;j<poly.length;j++)dist[j]+=poly[j];
   if(max>high){best.length=0;high=max;}if(max===high&&best.length<5)best.push({r:2*m+1,shared:g,signatures:ww});
  }
 }
 if(dist.reduce((s,v)=>s+v,0)!==4*2**counts.size)throw Error('total signatures');
 return {common,oddPrimes:counts.size,dist,high,best};
}
function optimalPrimePatterns(tables,high){
 const counts=new Map;for(const t of tables)for(const p of t.odd)counts.set(p,(counts.get(p)||0)+1);
 const odds=[...counts.keys()].sort((a,b)=>a-b),common=odds.filter(p=>counts.get(p)>1),out=[];
 for(let m=0;m<4;m++){const local=tables.map(t=>{const sh=t.odd.filter(p=>counts.get(p)>1),priv=t.odd.filter(p=>counts.get(p)===1),pos=sh.map(p=>common.indexOf(p)),lists=Array.from({length:1<<sh.length},()=>[[],[]]);
  for(let b=0;b<t.rows[m].length;b++){let k=0;for(const[i,p]of sh.entries())k|=(b>>t.odd.indexOf(p)&1)<<i;let h=0n;for(const p of priv)if(b>>t.odd.indexOf(p)&1)h|=1n<<BigInt(odds.indexOf(p));
   lists[k][Number(t.rows[m][b]==='0')].push(h);}
  return {pos,lists};
 });
 for(let g=0;g<1<<common.length;g++){const selected=[];let hits=0;for(const l of local){let k=0;for(const[j,p]of l.pos.entries())k|=(g>>p&1)<<j;const [f,t]=l.lists[k];if(t.length){hits++;selected.push(t);}else selected.push(f);}
 if(hits!==high)continue;let mask=0n;for(const[i,p]of common.entries())if(g>>i&1)mask|=1n<<BigInt(odds.indexOf(p));let words=[mask];for(const list of selected)words=words.flatMap(v=>list.map(w=>v|w));for(const w of words)out.push([2*m+1,String(w)]);
 }}
 return {odds,out};
}
function firstOptimalPrime(patterns,upper){
 const {odds,out}=patterns,tries=[{},{},{},{}];for(const[r,s]of out){let p=tries[r>>1];const z=BigInt(s);for(const[i,l]of odds.entries()){const b=Number(z>>BigInt(i)&1n);p[b]??={};p=p[b];}}
 const signs=odds.map(p=>{const a=new Uint8Array(p);a.fill(1);a[0]=2;for(let i=1;i<=p/2;i++)a[i*i%p]=0;return a;});
 const k=5,W=8*odds.slice(0,k).reduce((a,b)=>a*b,1),wheel=[];
 for(let x=1;x<W;x+=2){let node=tries[(x%8)>>1];for(let j=0;j<k&&node;j++)node=node[signs[j][x%odds[j]]];if(node&&Object.keys(node).length)wheel.push([x,node]);}
 function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
 let candidates=0,matched=0;for(let base=0;base<=upper;base+=W)for(const[x,node]of wheel){const d=base+x;if(d>upper)break;candidates++;let p=node;for(let j=k;j<odds.length&&p;j++)p=p[signs[j][d%odds[j]]];if(!p)continue;matched++;if(prime(d))return {d,wheel:wheel.length,candidates,matched};}
 return {d:null,wheel:wheel.length,candidates,matched};
}
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const shapes=read('../nine-marked-quadratic-twists/twist-signs.json').shapes;
const census=read('../twist-selmer-4096/bounds.json'),sd=[];
for(let d=1;d<=4096;d++){let ok=true;for(let j=2;j*j<=d;j++)if(d%(j*j)===0){ok=false;break;}if(ok)sd.push(d);}
for(const record of read('certificate.json')){
 const b=record.base,tables=shapes.map(s=>primeTables(s,b)),mix=mixPrimeTables(tables);
 assert.deepEqual(mix.dist,record.dist);
 const patterns=optimalPrimePatterns(tables,mix.high);assert.deepEqual(patterns,record.maximal);assert.equal(patterns.out.length,mix.dist[mix.high]);
 const least=firstOptimalPrime(patterns,record.example.prime);assert.deepEqual(least,record.primeSearch);assert.equal(least.d,record.example.prime);
 let comparisons=0;
 for(const[i,s]of shapes.entries()){
  const model=primePattern(s,b),L=least.d;
  const signature=l=>model.odd.reduce((a,p,j)=>a|((localClass(BigInt(l),BigInt(p))>>1)<<j),0);
  const sig=signature(L),bounds=selmer({p:BigInt(s.p)*BigInt(b)*BigInt(L),q:BigInt(s.q)*BigInt(b)*BigInt(L),primes:[2,...model.odd,L].sort((a,b)=>a-b)}).rankBound;
  assert.deepEqual({p:s.p,q:s.q,signature:sig,bound:bounds},record.example.rows[i]);assert.equal(bounds,model.rank(L%8,sig));
  for(let l=3;b*l<=4096;l+=2){if(model.odd.includes(l)||b%l===0)continue;let prime=true;for(let h=3;h*h<=l;h+=2)if(l%h===0){prime=false;break;}if(!prime)continue;
   const j=sd.indexOf(b*l);assert.ok(j>=0);assert.equal(model.rank(l%8,signature(l)),parseInt(census[i].ranks[j],36));comparisons++;}
 }
 console.log(JSON.stringify({base:b,maximum:mix.high,signatures:patterns.out.length,leastPrime:least.d,twist:b*least.d,finiteCensusComparisons:comparisons}));
}
