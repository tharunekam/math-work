// Run: node three-exception-rare-residues.mjs (Node 20+, g++, GMP headers and libraries).
import {readFileSync,mkdtempSync,rmSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
const reference=[["two-weighted-exceptions.mjs","38cdd9366b4fcf09af92a8bd4592814af35d31bb"],["two-exception-census.json","2e678870c4fc62fa548f3e294bf4e0251727d453"],["two-exception-characteristic-costs.json","a3aaf0cf8820c7b3a90c37150a1c4e66418865f5"],["two-exception-prime-support-results.json","189d0f3476d9514f545c7b7602677a529465b30f"],["two-exception-localized-fibers.json","04315d4c6fa6137e1b47037e54ed400424375c59"],["two-exception-primitive-characteristics.json","5fe7718bbe6b6f4eb401abd012bc60a6583a072f"],["two-exception-large-residuals.json","ef4d510fadcae06758be5509347a2f077129f326"],["at-least-two-exceptional.json","22431078ae12bdd7c370562f1140cba3807bf590"],["coupled-ternary-towers.json","6382d103323061477b479ba2b8be90c314602245"],["doubled-prime-power-towers.json","9ee1be3627e68a60365c7a1517138b02acf87040"],["two-exception-final.mjs","a27034d7042f2a6ab90b015d8ead57143b723f7e"],["three-exception-heavy-rows.json","b8fdf6f03360701f692af0d735cf9af66fdd9d2d"],["primecert/received/receipt.json","a5948445c6fb193ed1dbf3024167a2ba26d2a351"]];
function readPin(name,sha){const b=readFileSync(name);if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('wrong input '+name);return b.toString()}
const values=reference.map(([n,h])=>{const s=readPin(n,h);return n.endsWith('.mjs')?s:JSON.parse(s)});
const prev=readPin('three-exception-nine-field-count.mjs','554cff2489bdab903878114866043ce559d311c7');
readPin('three-exception-small-divisor-scan.cpp','b8baa9c41501e259d452f915f14e1a01183625d9');
const core=prev.slice(prev.indexOf('function tinyCost'),prev.indexOf('function allNine')).replace('return {nine,G:String(G),genericRows','return {raw:base.raw_orders,nine,G:String(G),genericRows');
const [allSecond,exactT,tinyCost]=new Function(core+';return [allSecond,exactT,tinyCost]')();
const originalNine=prev.slice(prev.indexOf('function allNine'),prev.indexOf('function countThree')).replaceAll('128n*u>33n*S','8n*u>S').replaceAll('128n*BigInt(a)>33n*S','8n*BigInt(a)>S');
const allNine=new Function(originalNine+';return allNine')();
function rawUpper(p,d,census,one,local){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,T=exactT(d,String(p));
 function gcd(a,b){return b?gcd(b,a%b):a}const O=T/gcd(T,12),mod=BigInt(p),fib=[0n,1n];for(let j=2;j<12*O;j++)fib.push((fib[j-1]+fib[j-2])%mod);
 const xx=[],yy=[];for(let h=0;h<6;h++){xx.push(Int32Array.from({length:O},(_,j)=>Number(fib[2*h+12*j])));yy.push(Int32Array.from({length:O},(_,j)=>Number(fib[2*h+12*j]**2n%mod)))}
 const hist=[new Uint32Array(p),new Uint32Array(p)];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number(h%3!==0&&g%3!==0),ct=hist[k];for(const a of xx[h])for(const b of yy[g]){const r=a+b;ct[r<p?r:r-p]++}}
 const bet=[0,1].map(k=>Array.from({length:483},(_,j)=>BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][j]-1112)*S/4096n));
 const odd=[3,5].reduce((z,q,i)=>d%q===0?z*BigInt(census.survival[i+1])/S:z,S);
 const tot=16n*BigInt(O)**2n;return {p,d,T,hist:hist.map(t=>{if(t.reduce((a,b)=>a+b,0)!==Number(tot))throw Error('hist count');return t}),
 cost:(k,j,h)=>ceil(BigInt(h)*S**3n,tot*bet[k][j]*odd),minimum:bet.map(bs=>bs.reduce(min)),
 };}
function rawUpperSparse(p,d,census,one,local){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,T=exactT(d,String(p));
 function gcd(a,b){return b?gcd(b,a%b):a}const O=T/gcd(T,12),mod=BigInt(p),fib=[0n,1n];for(let j=2;j<12*O;j++)fib.push((fib[j-1]+fib[j-2])%mod);
 const xx=[],yy=[];for(let h=0;h<6;h++){xx.push(Array.from({length:O},(_,j)=>Number(fib[2*h+12*j])));yy.push(Array.from({length:O},(_,j)=>Number(fib[2*h+12*j]**2n%mod)))}
 const hist=[new Map,new Map];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number(h%3!==0&&g%3!==0),ct=hist[k];for(const a of xx[h])for(const b of yy[g]){const r=a+b;const v=r<p?r:r-p;ct.set(v,(ct.get(v)??0)+1)}}
 const bet=[0,1].map(k=>Array.from({length:483},(_,j)=>BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][j]-1112)*S/4096n));
 const odd=[3,5].reduce((z,q,i)=>d%q===0?z*BigInt(census.survival[i+1])/S:z,S);
 const tot=16n*BigInt(O)**2n;return {p,d,T,hist:hist.map(t=>{if([...t.values()].reduce((a,b)=>a+b,0)!==Number(tot))throw Error('hist count');return t}),
 cost:(k,j,h)=>ceil(BigInt(h)*S**3n,tot*bet[k][j]*odd),minimum:bet.map(bs=>bs.reduce(min)),
 };}
function extraProviders(rec,census,one,local){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
 const bet=[0,1].map(k=>Array.from({length:483},(_,j)=>BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][j]-1112)*S/4096n));
 function gcd(a,b){return b?gcd(b,a%b):a}
 return rec.map(t=>{const O=t.T/gcd(t.T,12),tot=16n*BigInt(O)**2n,odd=[3,5].reduce((z,q,i)=>t.d%q===0?z*BigInt(census.survival[i+1])/S:z,S);
 return {p:t.p,provider:(k,s)=>t.hists[k].map(([h,m])=>[min(ceil(BigInt(h)*S**3n,tot*bet[k][s]*odd),BigInt(t.prices[k])),m])}
 });
}
function countThree(tables,baseline){
 const S=1n<<60n;
 const product=xs=>xs.reduce((a,b)=>a*b,1n),P=product(tables.map(x=>BigInt(x.p)));const certified=[];
 for(let k=0;k<2;k++){const rows=[];
 for(let s=0;s<483;s++){const G=BigInt(baseline[k][s]);if(8n*G<S||3n*G>=S)throw Error("invalid clipping");
  const hs=tables.map(t=>{const seen=new Set,counts=new Map;
  if(t.provider){for(const [v,m] of t.provider(k,s)){if(v>G)counts.set(v,(counts.get(v)??0)+m)}}else for(const [r,val] of t.rows[k][s]){if(r<0||r>=t.p||seen.has(r))throw Error('residue range');seen.add(r);
   const z=BigInt(val);if(z>G)counts.set(z,(counts.get(z)??0)+1)}
  const bins=Array.from(counts,([v,m])=>({v,m})).sort((x,y)=>x.v<y.v?-1:1);
   let total=t.p-bins.reduce((a,b)=>a+b.m,0);const low=total;for(const b of bins){total+=b.m;b.prefix=total}return {low,bins}});
  function multiplicity(h,t){let a=0,b=h.bins.length;while(a<b){const m=(a+b)>>1;if(h.bins[m].v<=t)a=m+1;else b=m}return a?h.bins[a-1].prefix:h.low}
  let good=product(hs.map(h=>BigInt(h.low)));
  for(let i=0;i<hs.length;i++)for(const x of hs[i].bins){
   if(x.v+2n*G<S)good+=BigInt(x.m)*product(hs.map((h,j)=>i===j?1n:BigInt(h.low)));
   for(let j=0;j<hs.length;j++)if(i!==j)for(const y of hs[j].bins){
    if(x.v<y.v||(x.v===y.v&&i>j))continue;const maxThird=S-1n-x.v-y.v;if(maxThird<G)continue;
    let w=BigInt(x.m*y.m);
    for(let a=0;a<hs.length;a++)if(a!==i&&a!==j){const cap=y.v-(a<j?1n:0n);w*=BigInt(multiplicity(hs[a],cap<maxThird?cap:maxThird))}
    good+=w;
   }
  }
  if(good<0n||good>P)throw Error('count');rows.push(String(good));
 }
 certified.push(rows);
 }
 const sums=certified.map(rs=>rs.reduce((a,b)=>a+BigInt(b),0n)),den=483n*P;
 return {field_moduli:tables.map(t=>t.p),scale:String(S),unnamed_caps:baseline,measure_denominator_per_parity:String(den),certified_per_parity:sums.map(String),certified_both_parities:String(sums[0]+sums[1]),total_both_parities:String(2n*den),by_binary_signature:certified};
}
function tailCharges(raw,reduction,scan,census,one,local,count){
 const S=1n<<60n;
 function prime(n){for(let q=2;q*q<=n;q++)if(n%q===0)return false;return n>=2}
 const parsed=new Map(scan.trim().split('\n').map(s=>{const [d,b,nt,k,...qs]=s.split(' ').map(Number);if(b!==2**32||qs.length!==k)throw Error('scan validation');return [d,qs.filter(prime)]}));
 const charged=[];
 for(const r of reduction.genericRows){const f=r.fields.find(f=>f.p===null);if(!f||f.price.every(p=>8n*BigInt(p)<=S))continue;
 const rr=raw.find(t=>t.d===r.d);let U=BigInt(rr.unknown_primitive);const B=r.unknown_has_large_cutoff?1n<<36n:1n<<32n;
 if(!r.unknown_has_large_cutoff){if(!parsed.has(r.d))throw Error('missing primitive scan');for(const p of parsed.get(r.d)){const Q=BigInt(p);if(U%Q!==0n)throw Error('unbound factor');while(U%Q===0n)U/=Q}}
 let slots=0;for(let w=U;w>=B+1n;w/=B+1n)slots++;
 const odd=[3,5].reduce((a,q,i)=>r.d%q===0?a*BigInt(census.survival[i+1])/S:a,S);
 charged.push({d:r.d,bound:String(B),slots,odd:String(odd),cap:f.price});
 }
 const loss=[],counts=[];for(let k=0;k<2;k++){
  const rows=[],mass=[];for(let j=0;j<483;j++){
  const beta=BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][j]-1112)*S/4096n;
  let delta=0n;for(const r of charged){if(8n*BigInt(r.cap[k])<=S)continue;const N=(8n*S*S)/(beta*BigInt(r.odd));const B=BigInt(r.bound)+1n;delta+=(BigInt(r.slots)*N*S+B-1n)/B}
  if(delta>=S)throw Error('tail budget');rows.push(String(delta));mass.push(BigInt(count.by_binary_signature[k][j])*(S-delta))}
  loss.push(rows);counts.push(String(mass.reduce((a,b)=>a+b,0n)));
 }
 const den=BigInt(count.measure_denominator_per_parity)*S;
 return {tail_orders:charged,upper_loss_per_signature:loss,certified_per_parity:counts,denominator_per_parity:String(den),total_numerator:String(BigInt(counts[0])+BigInt(counts[1])),total_denominator:String(2n*den)};
}
const reduction=allSecond(values),[weighted,census,stock,known,local,primitive,late,one]=values;
const order=reduction.raw.filter(r=>r.unknown_digits>0&&!reduction.genericRows.find(q=>q.d===r.d).unknown_has_large_cutoff).sort((a,b)=>b.d-a.d);
const scanInput=order.map(r=>r.d+' '+r.unknown_primitive).join('\n')+'\n';
const tmp=mkdtempSync(join(tmpdir(),'w47-small-divisor-'));let scan;
try{const exe=join(tmp,'scan');execFileSync('g++',['-O3','-std=c++17','three-exception-small-divisor-scan.cpp','-lgmpxx','-lgmp','-o',exe]);scan=execFileSync(exe,['4294967296'],{input:scanInput,encoding:'utf8'})}finally{rmSync(tmp,{recursive:true,force:true})}
const cuts=scan.trim().split('\n').map(s=>s.split(' ').map(Number));if(cuts.length!==order.length||cuts.some((c,i)=>c[0]!==order[i].d))throw Error('missing scan order');
function isPrimeSmall(p){for(let j=2;j*j<=p;j++)if(!(p%j))return false;return p>=2}
const nine=allNine(values,reduction.nine),twelve=new Set(['20641','271','811','1601','3041','8641','1801','81647','9721','77761','11128427','10783342081']),expanded=[],binned=[],checked=new Set,S=1n<<60n;
for(const row of reduction.genericRows){
 const qs=cuts.find(x=>x[0]===row.d)?.slice(4).filter(isPrimeSmall)??[];
 for(const f of row.fields){
  if(f.price.every(x=>8n*BigInt(x)<=S))continue;
  for(const q of (f.p?[f.p]:qs.map(String))){
   if(reduction.nine.includes(q))continue;
   if(checked.has(q))throw Error('repeated extra');checked.add(q);const p=Number(q),d=row.d,T=exactT(d,q);
   if(!twelve.has(q)){const b=tinyCost(q,T,d,census);if(8n*BigInt(b.upper)>S)throw Error('unresolved named field '+q);binned.push({d,...b});continue}
   const sparse=p>100000;const t=(sparse?rawUpperSparse:rawUpper)(p,d,census,one,local);
   const hists=t.hist.map(h=>{const c=new Map;if(sparse)c.set(0,p-h.size);for(const x of (sparse?h.values():h))c.set(x,(c.get(x)||0)+1);return [...c].sort((a,b)=>a[0]-b[0])});
   expanded.push({p,d,T,prices:f.price,hists})
  }
 }
}
if(expanded.length!==12||binned.length!==3)throw Error('characteristic census');
const fieldOrder=[20641,271,811,1601,3041,8641,1801,81647,9721,77761,11128427,10783342081];
expanded.sort((a,b)=>fieldOrder.indexOf(a.p)-fieldOrder.indexOf(b.p));
const coreCount=countThree([...nine,...extraProviders(expanded,census,one,local)],[0,1].map(()=>Array(483).fill(String(S/8n))));
const rare=tailCharges(reduction.raw,reduction,scan,census,one,local,coreCount);
console.log(JSON.stringify({scan_commands:['g++ -O3 -std=c++17 three-exception-small-divisor-scan.cpp -lgmpxx -lgmp -o scan','./scan 4294967296'],scan_lines:cuts,binned,expanded,coreCount,rare}));
