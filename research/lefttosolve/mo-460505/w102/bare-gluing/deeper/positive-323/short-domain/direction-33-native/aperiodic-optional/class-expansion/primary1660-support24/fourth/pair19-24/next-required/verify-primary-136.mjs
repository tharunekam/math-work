import fs from 'node:fs';
import { createHash } from 'node:crypto';
import { pathToFileURL } from 'node:url';

export function check(q,decode,hash){
  const {record,native,first,old,triangles,p0,p1,edges,base}=q,N=2187;
  function need(p,m){if(!p)throw Error(m);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function add(a,b){
    let s=0; for(let w=1;w<N;w*=3)s+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return s;
  }
  const neg=x=>add(x,x),rep=x=>Math.min(x,neg(x));
  const arms=(d,t)=>[...new Set([d,rep(add(d,t)),rep(add(d,neg(t)))])].sort((a,b)=>a-b);
  const code=(d,t)=>arms(d,t)[0]*N+t,canon=c=>code(Math.floor(c/N),c%N);
  function stream(b) {
    let i=0;
    function next(){let x=0;for(let j=0;j<6;j++){need(i<b.length,'truncated');let k=b[i++];x+=(k&127)*128**j;if(k<128)return x;}throw Error('varint');}
    return {next,has:()=>i<b.length};
  }
  function proofClauses(p){
    const b=decode(p.packed_base64);need(hash(b)===p.packed_sha256,'triangle roster hash');
    const r=stream(b),seq=()=>Array.from({length:r.next()},()=>r.next());
    const rows=[];for(let n=r.next();n-->0;){
      rows.push(seq());r.next();for(let j=2*r.next();j-->0;)r.next();r.next();r.next();seq();seq();
      for(let j=5*r.next();j-->0;)r.next();
    }
    need(rows.length===2784&&!r.has(),'triangle roster length');return rows;
  }
  function historicalClauses(p){
    const r=stream(decode(p.packed_base64)),dict=[],rows=[];
    for(let v=0,n=r.next();n-->0;){v+=r.next();dict.push(v);}
    let prev=[];for(let n=p.clauses;n-->0;){
      const h=r.next(),z=r.next(),row=prev.slice(0,h);need(h<=prev.length&&z>0,'clause prefix');
      for(let i=0,v=row.at(-1)??0;i<z;i++){v+=r.next();row.push(v);}
      rows.push(row.map(k=>dict[k]));prev=row;
    }
    need(!r.has()&&rows.length===73237,'historical extent');return rows;
  }
  const h=historicalClauses(old),g=proofClauses(triangles);
  need(native.conditional_remaining_native_id===1351&&eq(native.remaining_table,record.primary.table),'native host');
  const fixed=new Set([N,...native.remaining_table.map(p=>code(...p))]);
  const bytes=decode(base.raw_base64),banned=i=>Boolean(bytes[i>>3]&(1<<(i&7)));
  need(bytes.length===597872&&hash(bytes)===record.initial_sha256,'baseline hash');
  function introduce(c){
    need(canon(c)===c&&!fixed.has(c),'invalid key');
    for(const d of arms(Math.floor(c/N),c%N)){
      const i=d*N+c%N;need(!banned(i),'old signed cell');bytes[i>>3]|=1<<(i&7);
    }
  }
  need(eq(first.exclusions,record.first_group)&&first.exclusions.length===15,'first roster');
  for(const x of first.exclusions){
    const self=code(x.d,x.t),p=x.certificate;need(eq(x.axes,arms(x.d,x.t)),'incorrect signed arms');
    if(p.cap_pair){
      const [a,b]=p.cap_pair;need(x.t===0&&new Set([a,b,x.d]).size===3&&fixed.has(a*N)&&fixed.has(b*N)&&
        [rep(add(a,b)),rep(add(a,neg(b)))].includes(x.d),'projective cap');
    }else{
      const row=(p.source==='historical'?h:g)[p.row];
      need(eq(row,p.cells)&&row.includes(self)&&row.every(c=>c===self||fixed.has(c)),'prior clause');
    }
    introduce(self);
  }
  need(hash(bytes)===record.prior_negative_bitmap_sha256_after_first_group,'fifteen-root hash');
  const marks=[new Map(),new Map()],proven=new Set();
  const horns=edges.edges.flatMap(([a,bs])=>bs.map(b=>[canon(a),canon(b)]));
  need(horns.length===402,'Horn input');
  for(const {cell,proof:p} of record.proofs){
    if(p.kind==='binary'){
      need(p.literals.length===2&&p.literals.includes(cell)&&p.literals.every(x=>x===cell||fixed.has(x)),'binary fixed endpoint');
      need(marks[p.source]&&!marks[p.source].has(p.index),'duplicate ordinal');
      marks[p.source].set(p.index,p.literals);proven.add(cell);
    }else if(p.kind==='prior'||p.kind==='fifteen'){
      need(banned(cell),'negative antecedent');proven.add(cell);
    }else need(p.kind==='horn','unknown proof');
  }
  function roster(p,j){
    const num=p.count??p.rows, r=stream(decode(p.packed_base64??p.leb128_base64));
    const buf=new Uint8Array(num*8),view=new DataView(buf.buffer);let a=0,b=0,n=0;
    function emit(x,y){
      need(x<y&&(!n||a<x||a===x&&b<y),'binary order');
      if(marks[j].has(n))need(eq(marks[j].get(n),[x,y]),'binary reference');
      view.setUint32(n*8,x,true);view.setUint32(n*8+4,y,true);a=x;b=y;n++;
    }
    if(j===0)while(r.has()){
      const x=a+r.next(),z=r.next();need(z>0,'group size');
      for(let i=0,y=0;i<z;i++){y+=r.next();emit(x,y);}
    }else while(r.has()){const d=r.next();emit(a+d,(d?0:b)+r.next());}
    need(n===num&&[...marks[j].keys()].every(k=>k>=0&&k<n),'binary count');
    need(hash(buf)===(p.raw_le_u32_pairs_sha256??p.raw_pair_sha256),'binary checksum');return n;
  }
  const rosters=[roster(p0,0),roster(p1,1)];
  let change=true;
  while(change){change=false;for(const {cell,proof:p} of record.proofs)if(p.kind==='horn'&&!proven.has(cell)){
    need(eq(horns[p.index],[cell,p.implies]),'Horn index');
    if(banned(p.implies)||proven.has(p.implies)){proven.add(cell);change=true;}
  }}
  need(record.additional_orbits.length===121&&new Set(record.additional_orbits).size===121,'long list');
  for(const c of record.additional_orbits){need(c%N!==0&&proven.has(c),'unproved long orbit');introduce(c);}
  let count=0;for(const v of bytes)for(let b=v;b;b&=b-1)count++;
  const checksum=hash(bytes);need(count===1576253&&checksum===record.result.sha256,'final mask');
  return {condition:[1297,33],primary:[7,1351],new_orbits:136,new_cells:388,
    examined_binary_pairs:rosters,forbidden_conditional_cells:count,sha256:checksum};
}

// Execute from the repository root. The second entry on each line is its source commit.
const sources = {
  "record": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/primary-136-signed-exclusions.json",
    "e5f0725639db727e1f6630fe5863edff1b8fa5e0"
  ],
  "native": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-after-primary1664.json",
    "d3aaf106724d5b94b8c9188399643961d89d9f20"
  ],
  "first": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/fifteen-primary-signed-exclusions.json",
    "57f2616c00c16160fc24929eb3a67f78b8d7fa14"
  ],
  "old": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json",
    "4cd385ab4247ccf84e1a5aa31b4d7907821d7d59"
  ],
  "triangles": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-2784-signed-clauses.json",
    "df114bf1ccd33c2764342ccd074f0e14779d742e"
  ],
  "p0": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-9735/canonical-320158.json",
    "2c8f2dee745a27fab480b96e4d31feda08aebe50"
  ],
  "p1": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/canonical-209851.json",
    "6573927babf9ffe44952fb47853dd39b58935283"
  ],
  "edges": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json",
    "f53932c2d53f719fe488c0f0858f55c1ce59e0f7"
  ],
  "base": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/conditional-1575865-base.json",
    "c550e62c5e05b7313bbb5d07e21245df527e653a"
  ]
};
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const input=Object.fromEntries(Object.entries(sources).map(([k,[p]])=>[k,JSON.parse(fs.readFileSync(p,'utf8'))]));
  console.log(JSON.stringify(check(input,s=>Uint8Array.from(Buffer.from(s,'base64')),
    b=>createHash('sha256').update(b).digest('hex'))));
}
