import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function rowsAndMasks(s) {
 const M=7131954555180n,B=10n**17n,W=14022n;
 const parse=[...s.matchAll(/def ((?:pat|clip)(\d+)) : BasisPattern := ⟨(\d+),0x([0-9a-f]+),(\d+),/g)];
 const entries=parse.map(m=>{const q=BigInt(m[3]),a=BigInt("0x"+m[4]),v=BigInt(m[5]);let pattern=0n;for(let i=0n;i<q;i++)if(a>>(M*i%q)&1n)pattern|=1n<<i;const len=W+q,rep=(len+q-1n)/q,base=pattern*((1n<<(rep*q))-1n)/((1n<<q)-1n);return{name:m[1],q,base,v}});
 const first=[...s.matchAll(/private def fusedPart\d+ : List ℕ := \[([\d, ]+)\]/g)].flatMap(m=>m[1].split(',').map(x=>BigInt(x.trim())));
 const last=[[19n,3206n],[47n,1241303925602n]];let rows=first.map(r=>[7986511260n,r]);for(const [q,mask] of last){let next=[];for(const [m,r] of rows)for(let t=0n;t<q;t++){const a=r+m*t;if(mask>>(a%q)&1n)next.push([m*q,a]);}rows=next}
 return{B,W,M,rows:rows.map(x=>x[1]),entries}
}

function prepareOwners(s,rows,M) {
 const groups=[...s.matchAll(/private def group(\d+) : Group := ⟨(\d+),0x([0-9a-f]+),\[([^\n]*)\]⟩/g)].map(g=>({q:BigInt(g[1]),rs:new Map([...g[4].matchAll(/\((\d+),⟨(\d+),(\d+),(\d+)⟩\)/g)].map(x=>[BigInt(x[1]),x.slice(2,5).join(',')]))}));
 const repr=s.match(/def representatives : List [^\n]+/)[0];
 const remain=new Map([...repr.matchAll(/\((\d+),⟨(\d+),(\d+),(\d+)⟩\)/g)].map(x=>[BigInt(x[1]),x.slice(2,5).join(',')]));
 const owners=[],id=new Map(),ws=[];let literals=0;
 for (const [rs,hex] of rows){const r=BigInt(rs);const jj=BigInt('0x'+hex).toString(2);
 for(let t=0;t<jj.length;t++)if(jj[jj.length-1-t]==='1'){const n=r+M*BigInt(t);if(n===1n)continue;if(n%278460n!==1n)throw Error('wrong base');
 const k=n/278460n;let w;for(const g of groups){const z=g.rs.get(k%g.q);if(z){w=z;break}}if(!w){w=remain.get(k);literals++;}if(!w)throw Error('missing '+n);
 const [a,b,c]=w.split(',').map(BigInt),m=5n*a*b*c-1n;
 if(a<1n || b<1n || c<1n||m<=108n || 108n*5n*b*b*c>(m-108n)*2241206n || (a*n+b)%m!==0n)throw Error('bad '+n);
 if(!id.has(w)){id.set(w,id.size);ws.push(w)}owners.push([Number(k),id.get(w)])
 }}owners.sort((a,b)=>a[0]-b[0]);return{owners,ws,literals};
}
function packOwners(owners,ws,nb=4093,slots=17851) {
 const buckets=Array.from({length:nb},()=>[]);for(const [k,id] of owners)buckets[k%nb].push([Math.floor(k/nb)%slots,id]);
 const picks=Array(nb).fill(0),values=Array(slots).fill(-1);
 for(const [i,b] of buckets.map((b,i)=>[i,b]).sort((a,d)=>d[1].length-a[1].length)){
 if(new Set(b.map(t=>t[0])).size!==b.length)throw Error('h2 collision');let d=0;
 while(!b.every(([r])=>values[(r+d)%slots]<0)){if(++d>=slots)throw Error('no displacement '+i)}
 for(const [r,id] of b)values[(r+d)%slots]=id;picks[i]=d;}
 for(const [k,id] of owners){if(values[(Math.floor(k/nb)+picks[k%nb])%slots]!==id)throw Error('readback')}
 return{nb,slots,picks,values:values.map(v=>Math.max(0,v)),ws};
}

function packNumbers(xs, bits) {
 const out=[];
 for(let j=0;j<xs.length;j+=32){let word=0n;for(let i=0;i<32&&j+i<xs.length;i++){const value=BigInt(xs[j+i]);if(value<0||value>=(1n<<BigInt(bits)))throw Error('packed width');word|=value<<BigInt(i*bits);}out.push('0x'+word.toString(16));}
 return '#['+out.join(',')+']';
}
function changeBlock(s,start,stop,replacement){
 const a=s.indexOf(start),b=s.indexOf(stop,a+1);if(a<0||b<0)throw Error('missing section '+start);return s.slice(0,a)+replacement+s.slice(b);
}
function regularRows(source) {
 const {B,W,M,rows,entries}=rowsAndMasks(source);
 const tails=entries.filter(e=>e.name.startsWith('pat'));if(tails.length!==20||rows.length!==22950)throw Error('unexpected sieve geometry');
 const out=[];
 for(const r of rows){let a=(1n<<((B-r)/M+1n))-1n;for(const e of tails){a &=e.base>>(e.v*r%e.q);if(!a)break;}if(a)out.push([r.toString(),a.toString(16)]);}
 return out;
}
function emitDirect(source){
 const rows=regularRows(source),d=prepareOwners(source,rows,7131954555180n),packed=packOwners(d.owners,d.ws,4231,18433);
 if(d.owners.length!==15826||packed.ws.length!==1153||d.literals!==66)throw Error('wrong witness coverage');
 const table=packed.ws.map(w=>{const [r,s,t]=w.split(',').map(BigInt);return r+(s<<10n)+(t<<21n)});
 const bank=[
  'private def bucketShift : Array ℕ := '+packNumbers(packed.picks,9),
  'private def slotWitness : Array ℕ := '+packNumbers(packed.values,11),
  'private def witnessWords : Array ℕ := '+packNumbers(table,30),
  'def chosen (n : ℕ) : Witness :=\n  let k := n/278460\n  let d := unpack bucketShift 9 (k%4231)\n  let i := unpack slotWitness 11 ((k/4231+d)%18433)\n  let w := unpack witnessWords 30 i\n  ⟨w%1024,(w>>>10)%2048,w>>>21⟩',''
 ].join('\n\n');
 let s=source.replace(/\/-! A first-disjunct[^\n]*-\//,'/-! A five-prime CRT wheel and twenty periodic masks restrict the final arithmetic checks. Each surviving index selects one explicitly verified Vaughan witness. -/');
 s=changeBlock(s,'structure Group where','def ws19 :',bank);
 s=changeBlock(s,'private def group179 :','end SierpinskiFused','');
 s=changeBlock(s,'def compatible (e : BasisPattern)','end SierpinskiBitmapRange17','');
 s=changeBlock(s,'def good (n : ℕ) :','def masks :','def good (n : ℕ) : Bool := decide (n=1) || SierpinskiFused.accepts n (SierpinskiFused.chosen n)\n\n');
 s=changeBlock(s,'theorem good_weight {n : ℕ}','end SierpinskiFiniteRange17',
  'theorem good_weight {n : ℕ} (hn : n≠1) (_base : n%278460=1) (hc : good n=true) :\n    SierpinskiVaughan.weighted n := by\n  have cases\' : n=1 ∨ SierpinskiFused.accepts n (SierpinskiFused.chosen n)=true := by\n    simpa only [good,Bool.or_eq_true,decide_eq_true_eq] using hc\n  exact SierpinskiFused.accepts_sound (cases\'.resolve_left hn)\n');
 s=s.replace('intersectRows r (tables ++ clips)','intersectRows r tables');
 s=changeBlock(s,'  by_cases grouped :','  let t := n/stride','');
 s=changeBlock(s,'      rcases List.mem_append.mp he with ordinary|extra','  have cap : t < 2^(14','      rw [shiftedRow_bit stride e r ht,row_sound he ht, ←heq]\n      have hmem : (e.q,e.mask) ∈ tailMasks := by\n        rw [←tables_tests]\n        exact List.mem_map.mpr ⟨e,he,rfl⟩\n      exact List.all_eq_true.mp hp (e.q,e.mask) hmem\n');
 s=s.replace('lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (base : n%278460=1)','lemma verified_sound {n r : ℕ} (hn : n ≤ bound) (_base : n%278460=1)');
 if(/groupHit|SierpinskiFused.Group|compatible e|clip179/.test(s))throw Error('dangling group');
 return{source:s,rows:rows.length,survivors:d.owners.length+1,literals:d.literals,families:packed.ws.length,slots:packed.slots,buckets:packed.nb};
}

function sparseRegister(original,core) {
 const rows=regularRows(original).sort((a,b)=>Number(BigInt(a[0])-BigInt(b[0])));
 const data=prepareOwners(original,rows,7131954555180n);
 const witnessID=new Map(data.ws.map((w,i)=>[w,i]));
 const byK=new Map(data.owners);
 const rowKeys=[],entries=[];
 let maxCount=0;
 for(const [rRaw,h] of rows){
   const start=entries.length,r=BigInt(rRaw),text=BigInt('0x'+h).toString(2);
   for(let t=0;t<text.length;t++)if(text[text.length-1-t]==='1') {
     const n=r+7131954555180n*BigInt(t),i=n===1n?0:byK.get(Number(n/278460n));
     if(i===undefined||t>=16384)throw Error('missing owner');
     entries.push(t+16384*i);
   }
   const len=entries.length-start;maxCount=Math.max(len,maxCount);
   const x=Number((r/278460n)*89111173n%2147483647n);
   rowKeys.push([x,8*start+len]);
 }
 const bank=packOwners(rowKeys,[],4357,12457);
 const witnessWords=data.ws.map(w=>{const [r,s,t]=w.split(',').map(BigInt);return r+(s<<10n)+(t<<21n);});
 if(entries.length!==15827||bank.picks.some(v=>v>511)||maxCount!==6)throw Error('wrong geometry');
 let s=emitDirect(original).source;
 s=changeBlock(s,'private def bucketShift :','def ws19 :',[
   'private def bucketShift : Array ℕ := '+packNumbers(bank.picks,9),
   'private def rowHeaders : Array ℕ := '+packNumbers(bank.values,17),
   'private def positionWitness : Array ℕ := '+packNumbers(entries,25),
   'private def witnessWords : Array ℕ := '+packNumbers(witnessWords,30),
   'def rowHeader (r : ℕ) : ℕ :=\n  let x := (r/278460*89111173)%2147483647\n  let d := unpack bucketShift 9 (x%4357)\n  unpack rowHeaders 17 ((x/4357+d)%12457)',
   'def entry (i : ℕ) : ℕ × ℕ :=\n  let word := unpack positionWitness 25 i\n  (word%16384,word>>>14)',
   'def chosen (id : ℕ) : Witness :=\n  let word := unpack witnessWords 30 id\n  ⟨word%1024,(word>>>10)%2048,word>>>21⟩',
   ''
 ].join('\n\n'));
 const helper=core.slice(core.indexOf('namespace SierpinskiSparseEntries')).replace('#print axioms sound\n\n','');
 s=changeBlock(s,'namespace SierpinskiOccupied','namespace SierpinskiBitmapRange17',helper+'\n');
 s=changeBlock(s,'def good (n : ℕ) :','def masks :',
   'def good (n : ℕ) : Prop := n=1 ∨ SierpinskiVaughan.weighted n\n\n'+
   'def directAccept (n id : ℕ) : Bool := decide (n=1) || SierpinskiFused.accepts n (SierpinskiFused.chosen id)\n\n'+
   'theorem directAccept_sound {n id : ℕ} (ok : directAccept n id=true) : good n := by\n  have disj : n=1 ∨ SierpinskiFused.accepts n (SierpinskiFused.chosen id)=true := by\n    simpa only [directAccept,Bool.or_eq_true,decide_eq_true_eq] using ok\n  exact disj.imp_right SierpinskiFused.accepts_sound\n\n');
 s=changeBlock(s,'theorem good_weight {n : ℕ}','end SierpinskiFiniteRange17',
   'theorem good_weight {n : ℕ} (hn : n≠1) (_base : n%278460=1) (hc : good n) :\n    SierpinskiVaughan.weighted n := hc.resolve_left hn\n');
 s=changeBlock(s,'def verified (r : ℕ) :','def headMasks :',
   'def verified (r : ℕ) : Bool :=\n  let bits := bitmap r\n  if bits=0 then true else\n    let h := SierpinskiFused.rowHeader r\n    SierpinskiSparseEntries.verify SierpinskiFused.entry\n      (fun t id => SierpinskiFiniteRange17.directAccept (r+stride*t) id) (h%8) (h/8) bits\n\n');
 s=changeBlock(s,'  have cap : t < 2^(14','lemma scan_sound',
   '  have ne : bitmap r ≠ 0 := by\n    intro zero\n    simp [zero] at hb\n'+
   '  let h := SierpinskiFused.rowHeader r\n  let accept := fun t id => SierpinskiFiniteRange17.directAccept (r+stride*t) id\n'+
   '  have ok : SierpinskiSparseEntries.verify SierpinskiFused.entry accept (h%8) (h/8) (bitmap r)=true := by\n'+
   '    simpa only [verified,if_neg ne,h,accept] using hc\n'+
   '  obtain ⟨id,hit⟩ := SierpinskiSparseEntries.sound SierpinskiFused.entry accept (h%8) (h/8) (bitmap r) t hb ok\n'+
   '  have res : SierpinskiFiniteRange17.good (r+stride*t) := SierpinskiFiniteRange17.directAccept_sound hit\n'+
   '  simpa only [←heq] using res\n\n');
 s=s.replaceAll('SierpinskiFiniteRange17.good n = true','SierpinskiFiniteRange17.good n');
 s=s.replace('Each surviving index selects one explicitly verified Vaughan witness.','Each nonempty row supplies at most six positions and witness indices. The kernel checks the arithmetic witness at each listed position and requires the remaining bitmap to vanish.');
 return {source:s,rows:rows.length,entries:entries.length,maxCount,distinctPositive:data.owners.length,witnesses:data.ws.length};
}

function rankPacked(original, core) {
 const rows=regularRows(original);
 const records=prepareOwners(original,rows,7131954555180n);
 const byK=new Map(records.owners);
 const maskLine=original.match(/def headMasks :[^\n]*:= \[(.*?)\]/)[1];
 const masks=[...maskLine.matchAll(/\((\d+),(\d+)\)/g)].map(m=>[Number(m[1]),BigInt(m[2])]);
 const radix=masks.map(([q,mask])=>{
   let rank=0, digits=0n;
   for(let i=0;i<q;i++){if(mask>>BigInt(i)&1n){digits|=BigInt(rank)<<BigInt(5*i);rank++;}}
   return{q,mask,digits,rank};
 });
 function ordinal(r){let z=0;for(const e of radix){const u=Number(r%BigInt(e.q));if(!(e.mask>>BigInt(u)&1n))throw Error('rejected prefix digit');z=z*e.rank+Number((e.digits>>BigInt(5*u))&31n);}return z;}
 const ordered=Array(22950).fill(null);
 for(const [r,h] of rows){const z=ordinal(BigInt(r));if(ordered[z])throw Error('collision');ordered[z]=[BigInt(r),BigInt('0x'+h)];}
 const logical=[],entries=[],blocks=[];let maxLen=0;
 for(let z=0;z<ordered.length;z++){
   const start=entries.length;let word=ordered[z]?.[1]??0n;
   if(word){const r=ordered[z][0],text=word.toString(2);for(let t=0;t<text.length;t++)if(text[text.length-1-t]==='1'){
     const n=r+7131954555180n*BigInt(t), id=n===1n?0:byK.get(Number(n/278460n));
     if(id===undefined)throw Error('missing witness');entries.push(16384*id+t);
   }}
   const count=entries.length-start;maxLen=Math.max(count,maxLen);
   if(z%64===0)blocks.push(BigInt(start));
   blocks[blocks.length-1]|=BigInt(count)<<BigInt(14+3*(z%64));logical.push([start,count]);
 }
 if(maxLen!==6||entries.length!==15827||records.ws.length!==1153)throw Error('direct check counts');
 let mask=0n;for(let j=0;j<22;j++)mask|=7n<<BigInt(9*j);
 for(let z=0;z<ordered.length;z++){
   const w=blocks[Math.floor(z/64)],u=(w>>14n)&((1n<<BigInt(3*(z%64)))-1n);
   const delta=((u&mask)+((u>>3n)&mask)+((u>>6n)&mask))%511n;
   if((w&16383n)+delta!==BigInt(logical[z][0]))throw Error('wrong rank prefix');
 }
 const leanRadix=radix.map(e=>'  let d'+e.q+' := (0x'+e.digits.toString(16)+' >>> (5*(r%'+e.q+'))) % 32').join('\n');
 const zExpr=radix.reduce((v,e,i)=>i?'('+v+'*'+e.rank+'+d'+e.q+')':'d'+e.q,'');
 const witnessWords=records.ws.map(w=>{const [r,s,t]=w.split(',').map(BigInt);return r+(s<<10n)+(t<<21n);});
 let s=sparseRegister(original,core).source;
 s=changeBlock(s,'private def bucketShift :','def entry (i : ℕ)',[
  'private def rowBlocks : Array ℕ := #['+blocks.map(w=>'0x'+w.toString(16)).join(',')+']',
  'private def positionWitness : Array ℕ := '+packNumbers(entries,25),
  'private def witnessWords : Array ℕ := '+packNumbers(witnessWords,30),
  'def rowStart (r : ℕ) : ℕ :=\n'+leanRadix+'\n  let z := '+zExpr+'\n  let w := (rowBlocks[z/64]?).getD 0\n  let u := (w>>>14) &&& ((1 <<< (3*(z%64)))-1)\n  let lane := 0x'+mask.toString(16)+'\n  let delta := ((u &&& lane)+((u>>>3) &&& lane)+((u>>>6) &&& lane))%511\n  w%16384+delta',''
 ].join('\n\n'));
 s=s.replaceAll('SierpinskiFused.rowHeader r','SierpinskiFused.rowStart r').replaceAll('(h%8) (h/8)','6 h');
 if(s.includes('rowHeader')||s.includes('bucketShift'))throw Error('unreplaced layout');
 return {source:s,allCRTOrdinals:ordered.length,packedRowBlocks:blocks.length,packedSlots:entries.length,maximumCertificateLength:maxLen};
}

const actual=readFileSync(process.argv[2]), core=readFileSync(process.argv[3],'utf8');
const git=createHash('sha1').update('blob '+actual.length+'\0').update(actual).digest('hex');
if(git!=='343afb8a351fb6472a1e6106112f2c4a059dd30e')throw Error('incorrect source '+git);
const {source,...details}=rankPacked(actual.toString('utf8'),core);
writeFileSync(process.argv[4],source);
console.log(JSON.stringify(details,null,2));
