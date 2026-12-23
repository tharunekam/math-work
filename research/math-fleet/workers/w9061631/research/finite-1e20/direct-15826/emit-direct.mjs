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

const actual = readFileSync(process.argv[2]);
const git = createHash('sha1').update('blob '+actual.length+'\0').update(actual).digest('hex');
if(git!=='343afb8a351fb6472a1e6106112f2c4a059dd30e')throw Error('wrong pinned W47 input '+git);
const {source,...counts} = emitDirect(actual.toString('utf8'));
writeFileSync(process.argv[3],source);
console.log(JSON.stringify(counts,null,2));
