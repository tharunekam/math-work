import fs from 'node:fs';
import { inflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { pathToFileURL } from 'node:url';

export function verify(packet, inputs, codec) {
  const {base,record,old,triangles,p1,edges,bankdata,domain,flags}=inputs, N=2187;
  function must(x,m){if(!x)throw Error(m);}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function add(a,b){let n=0;for(let w=1;w<N;w*=3)n+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return n;}
  const neg=x=>add(x,x),rep=x=>Math.min(x,neg(x)),sub=(a,b)=>add(a,neg(b));
  // Physical directions are F3-valued vectors modulo multiplication by -1.
  function familyAxes(d,t){return [...new Set([d,rep(add(d,t)),rep(sub(d,t))])];}
  const key=(d,t)=>N*Math.min(...familyAxes(d,t))+t,canonical=c=>key(Math.floor(c/N),c%N);
  function ints(b){
    let i=0;
    function next(){let v=0;for(let j=0;j<6;j++){must(i<b.length,'end of data');const k=b[i++];v+=(k&127)*128**j;if(k<128)return v;}throw Error('oversized varint');}
    return {next,avail:()=>i<b.length};
  }
  function tables(p){
    const b=codec.inflate(p.grouped_zlib_base64,p.grouped_bytes),v=new DataView(b.buffer,b.byteOffset,b.byteLength);
    must(codec.sha256(b)===p.grouped_sha256,'native table hash');
    const out=new Map();let at=0;
    for(let s=0;s<36;s++){
      must(b[at++]===s,'support order');const groups=v.getUint16(at,true);at+=2;
      for(let j=0;j<groups;j++){
        const dirs=[];for(let i=0;i<13;i++){dirs.push(v.getUint16(at,true));at+=2;}
        const count=v.getUint16(at,true);at+=2;
        for(let i=0;i<count;i++){
          const id=v.getUint16(at,true);at+=2;const vals=[0];
          for(let r=0;r<3;r++){const c=b[at++];vals.push(c&16?neg(dirs[c&15]):dirs[c&15]);}
          const bits=v.getUint32(at,true);at+=4;
          out.set(s+':'+id,dirs.map((d,l)=>[d,vals[(bits>>>(2*l))&3]]));
        }
      }
    }
    must(at===b.length&&out.size===59984,'complete native universe');return out;
  }
  const bank=tables(bankdata),h=packet.support29,fixed=h.fixed.map(k=>bank.get(k));
  must(same(h.fixed,['7:1351','19:4460','24:3161'])&&h.required_support===29,'scope');
  const bm=codec.decode(base.raw_base64);
  must(codec.sha256(bm)===record.initial_sha256,'baseline signed mask');
  for(const c of [...record.first_group.map(q=>q.d*N+q.t),...record.additional_orbits])for(const d of familyAxes(Math.floor(c/N),c%N)){
    const k=d*N+c%N;bm[k>>3]|=1<<(k&7);
  }
  must(codec.sha256(bm)===record.result.sha256,'conditional signed mask');
  const known=new Map([[1,0]]),cat=domain.catalogue;
  for(const tri of cat.specification){
    const pts=tri.map((r,j)=>3*cat.rows[r].reduce((v,d)=>3*v+d,0)+(cat.phases[r]+Number(j===2))%3);
    const t=pts.reduce(add,0);
    for(const x of pts)for(const y of pts)if(x!==y)known.set(rep(sub(x,y)),t);
  }
  must(known.size===109,'original signed geometry');
  const original=new Set([...known].map(p=>key(...p)));
  const req=new Map();for(const [k,p]of h.rejected)if(p.reason==='clause')req.set(p.source+':'+p.ordinal,p.lits);
  const b0=ints(codec.decode(old.packed_base64)),dict=[];let prev=[];
  for(let n=b0.next(),v=0;n-->0;){v+=b0.next();dict.push(v);}
  function testSource(s,i,row){const ref=req.get(s+':'+i);if(ref){must(same(ref,row),'clause ordinal');req.delete(s+':'+i);}}
  for(let i=0;i<old.clauses;i++){
    const prefix=b0.next(), suffix=b0.next(),r=prev.slice(0,prefix);let v=r.at(-1)??0;
    for(let s=0;s<suffix;s++){v+=b0.next();r.push(v);}
    testSource(0,i,r.map(k=>dict[k]));prev=r;
  }
  const tbytes=codec.decode(triangles.packed_base64);must(codec.sha256(tbytes)===triangles.packed_sha256,'physical archive');
  const b2=ints(tbytes);const seq=()=>Array.from({length:b2.next()},()=>b2.next());
  const n2=b2.next();for(let i=0;i<n2;i++){
    const r=seq();testSource(2,i,r);b2.next();for(let j=2*b2.next();j-->0;)b2.next();
    b2.next();b2.next();seq();seq();for(let j=5*b2.next();j-->0;)b2.next();
  }
  const b5=ints(codec.decode(p1.leb128_base64));let a=0,b=0,i=0;const flat=new Uint8Array(8*p1.rows),vw=new DataView(flat.buffer);
  while(b5.avail()){
    const d=b5.next();a+=d;b=(d?0:b)+b5.next();testSource(5,i,[a,b]);vw.setUint32(8*i,a,true);vw.setUint32(8*i+4,b,true);i++;
  }
  must(req.size===0&&!b0.avail()&&!b2.avail()&&i===209851&&codec.sha256(flat)===p1.raw_pair_sha256,'physical source coverage');
  const horns=edges.edges.flatMap(([a,bs])=>bs.map(b=>[canonical(a),canonical(b)])),seen=new Set();
  for(const [row,p]of h.rejected){
    must(row.startsWith('29:')&&bank.has(row)&&!seen.has(row),'native candidate');seen.add(row);
    const table=bank.get(row),facts=new Set(original);
    for(const t of [...fixed,table])for(const [d,v]of t)facts.add(key(d,v));
    for(const i of p.inferred??[]){const [x,y]=horns[i];must(facts.has(x),'missing antecedent');facts.add(y);}
    const incidence=new Map();for(const c of facts)for(const axis of familyAxes(Math.floor(c/N),c%N))incidence.set(axis,c%N);
    if(p.reason==='negative')must(facts.has(p.c)&&!!(bm[p.c>>3]&(1<<(p.c&7))),'negative cell');
    else if(p.reason==='common_nonshort'){
      const f=bank.get(p.source),v=new Map(table),w=new Map(f);
      must(h.fixed.includes(p.source)&&v.has(p.axis)&&w.has(p.axis)&&(v.get(p.axis)!==0||w.get(p.axis)!==0)&&
        !same(table,f),'distinct vector planes through a long direction');
    }else if(p.reason==='short_cap'){
      const [a,b,c]=p.axes;must(new Set(p.axes).size===3&&p.axes.every(v=>incidence.get(v)===0)&&
        [rep(add(a,b)),rep(sub(a,b))].includes(c),'collinear triple of short directions');
    }else if(p.reason==='clause')must(p.lits.every(x=>facts.has(x)),'forbidden signed clause');
    else throw Error('unsupported proof kind');
  }
  const s29=[...bank.keys()].filter(k=>k.startsWith('29:'));
  must(same(s29.filter(k=>!seen.has(k)),['29:1217'])&&s29.length===696,'incomplete compulsory support');
  const physical=codec.inflate(flags.flags_zlib_base64,1150*N);
  must(codec.sha256(physical)===flags.sha256,'base flags');
  const at=360*N,available=[],quad=[...fixed,bank.get('29:1217')];
  for(let x=0;x<N;x++)if(physical[at+x]===1)available.push(x);
  must(same(available,packet.bare_clauses.original_six_points),'base fragment');
  function replay(proof,signs){
    const S=new Set(available);must(proof.fragment===360,'fragment');
    for(const [x,y,d,t,z]of proof.trace){
      must(x!==y&&S.has(x)&&S.has(y)&&d===rep(sub(x,y))&&signs.has(key(d,t))&&add(z,add(x,y))===t,'physical join');
      S.add(z);
    }
    must(proof.terminal.every(x=>S.has(x)),'terminal membership');
    if(proof.reason==='capacity')must(new Set(proof.terminal).size>=28,'capacity');
    else must(proof.reason==='exterior'&&proof.terminal.length===1&&physical[at+proof.terminal[0]]===2,'negative point');
    return proof.trace.length;
  }
  const allFacts=new Set(original);for(const t of quad)for(const p of t)allFacts.add(key(...p));
  const finalJoins=replay(packet.forced_host_contradiction.proof,allFacts);
  const signed=packet.bare_clauses.clauses.map(({keys,proof})=>{
    must(keys.every(c=>allFacts.has(c)),'clause not inherited');return replay(proof,new Set([...original,...keys]));
  });
  return {native29:696,excluded_before_physical:seen.size,sole_signed_row:'29:1217',forced_host_witness_joins:finalJoins,
    independent_bare_clause_joins:signed,remaining_pairs:490,remaining_worlds:31};
}

const refs={
  "base": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/conditional-1575865-base.json",
    "c550e62c5e05b7313bbb5d07e21245df527e653a"
  ],
  "record": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/primary-136-signed-exclusions.json",
    "e5f0725639db727e1f6630fe5863edff1b8fa5e0"
  ],
  "old": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json",
    "4cd385ab4247ccf84e1a5aa31b4d7907821d7d59"
  ],
  "triangles": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-2784-signed-clauses.json",
    "df114bf1ccd33c2764342ccd074f0e14779d742e"
  ],
  "p1": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/canonical-209851.json",
    "6573927babf9ffe44952fb47853dd39b58935283"
  ],
  "edges": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json",
    "f53932c2d53f719fe488c0f0858f55c1ce59e0f7"
  ],
  "bankdata": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json",
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e"
  ],
  "domain": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fixed-host-quotient.json",
    "a6ee9d3fe929d630e71eb7b9293447805d47759f"
  ],
  "flags": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json",
    "a6ee9d3fe929d630e71eb7b9293447805d47759f"
  ]
};
// Run at the repository root. The second element of each input is its immutable commit.
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const inputs=Object.fromEntries(Object.entries(refs).map(([k,[p]])=>[k,read(p)]));
  const packet=read("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/world-107-native29-forced.json");
  const codec={decode:s=>Uint8Array.from(Buffer.from(s,'base64')),sha256:b=>createHash('sha256').update(b).digest('hex'),
    inflate:(s,n)=>{const a=inflateSync(Buffer.from(s,'base64'));if(a.length!==n)throw Error('size');return a;}};
  console.log(JSON.stringify(verify(packet,inputs,codec)));
}
