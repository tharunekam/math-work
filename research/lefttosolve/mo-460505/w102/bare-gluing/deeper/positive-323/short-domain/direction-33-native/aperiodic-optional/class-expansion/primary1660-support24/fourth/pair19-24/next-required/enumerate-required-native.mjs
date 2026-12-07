/* Exact signed native candidate enumeration for one additional compulsory mark.
 * Geometric coordinates are base-three digits, and each direction has the
 * smaller of its two nonzero representatives. A candidate is retired only when
 * a signed assignment, an incidence condition or a source-indexed physical
 * conjunction supplies the recorded positive contradiction.
 */
import { readFileSync } from 'node:fs';
import { inflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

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
  ],
  "p0": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-9735/canonical-320158.json",
    "2c8f2dee745a27fab480b96e4d31feda08aebe50"
  ],
  "stage31": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/conditional-31-native-relations.json",
    "8532d455332b4db5ece8ccef3cf8d99eff11d92f"
  ]
};
export function loadInputs(root) {
  const output={};
  for (const [name,[file]] of Object.entries(refs)) output[name]=JSON.parse(readFileSync(join(root,file),'utf8'));
  return output;
}
export const codec={
  sha256: bytes=>createHash('sha256').update(bytes).digest('hex'),
  decode: data=>Uint8Array.from(Buffer.from(data,'base64')),
  inflate: (data, length)=>{
    const bytes=inflateSync(Buffer.from(data,'base64'));
    if (bytes.length!==length) throw Error('Wrong mathematical input length');
    return bytes;
  },
};

export function geometry(inputs,codec){
  const N=2187;
  const low=Array.from({
    length:81
  },()=>new Uint8Array(81));
  for(let i=0;i<81;i++)for(let j=0;j<81;j++)low[i][j]=(i%3+j%3)%3+3*low[i/3|0][j/3|0];
  const add=(i,j)=>low[i%81][j%81]+81*low[i/81|0][j/81|0],opp=Uint16Array.from({
    length:N
  },(_,i)=>add(i,i)),rep=Uint16Array.from(opp,(x,i)=>Math.min(i,x)),sub=(x,y)=>add(x,opp[y]),arms=(d,t)=>[...new Set([d,rep[add(d,t)],rep[sub(d,t)]])],code=(d,t)=>N*Math.min(...arms(d,t))+t;
  const B=inputs.bankdata,b=codec.inflate(B.grouped_zlib_base64,B.grouped_bytes),dv=new DataView(b.buffer,b.byteOffset,b.byteLength);
  let x=0;
  const bank=new Map;
  for(let s=0;s<36;s++){
    if(b[x++]!==s)throw Error('support');
    const gs=dv.getUint16(x,true);
    x+=2;
    for(let g=0;g<gs;g++){
      const dirs=[];
      for(let i=0;i<13;i++){
        dirs.push(dv.getUint16(x,true));
        x+=2
      }
      const n=dv.getUint16(x,true);
      x+=2;
      for(let j=0;j<n;j++){
        const id=dv.getUint16(x,true);
        x+=2;
        const vals=[0];
        for(let k=0;k<3;k++){
          const c=b[x++];
          vals.push(c&16?opp[dirs[c&15]]:dirs[c&15]);
        }
        const model=dv.getUint32(x,true);
        x+=4;
        bank.set(s+':'+id,dirs.map((d,k)=>[d,vals[(model>>>(2*k))&3]]));
      }
    }
  }
  if(x!==b.length||bank.size!==59984||codec.sha256(b)!==B.grouped_sha256)throw Error('bank');
  const root=inputs.domain,D=new Int16Array(N).fill(-1);
  D[1]=D[2]=0;
  for(const tri of root.catalogue.specification){
    const p=tri.map((v,i)=>3*root.catalogue.rows[v].reduce((r,k)=>r*3+k,0)+(root.catalogue.phases[v]+Number(i===2))%3),t=p.reduce(add,0);
    for(const a of p)for(const h of p)if(a!==h)D[sub(a,h)]=t
  }
  return {
    N,codec,sub,add,opp,rep,bank,code,arms,D
  };
}
export function enumerate(inputs,G,record,mark){
  const {
    N,bank,rep,opp,add,sub,arms,code,D,codec
  }=G,pkg=inputs.record;
  const Q=codec.decode(inputs.base.raw_base64);
  for(const c of [...pkg.first_group.map(x=>x.d*N+x.t),...pkg.additional_orbits])for(const d of arms(c/N|0,c%N)){
    const i=d*N+c%N;
    Q[i>>3]|=1<<(i&7)
  }
  const no=c=>Boolean(Q[c>>3]&(1<<(c&7))),need=(a,m)=>{
    if(!a)throw Error(m)
  };
  need(codec.sha256(Q)===pkg.result.sha256,'negative union');
  function stream(b) {
    let i=0;
    function next(){
      let x=0;
      for(let j=0;j<6;j++){
        need(i<b.length,'truncated');
        let k=b[i++];
        x+=(k&127)*128**j;
        if(k<128)return x;
      }
      throw Error('varint');
    }
    return {
      next,has:()=>i<b.length
    };
  }
  function proofClauses(p){
    const b=codec.decode(p.packed_base64);
    need(codec.sha256(b)===p.packed_sha256,'triangle roster hash');
    const r=stream(b),seq=()=>Array.from({
      length:r.next()
    },()=>r.next());
    const rows=[];
    for(let n=r.next();n-->0;){
      rows.push(seq());
      r.next();
      for(let j=2*r.next();j-->0;)r.next();
      r.next();
      r.next();
      seq();
      seq();
      for(let j=5*r.next();j-->0;)r.next();
    }
    need(rows.length===2784&&!r.has(),'triangle roster length');
    return rows;
  }
  function historicalClauses(p){
    const r=stream(codec.decode(p.packed_base64)),dict=[],rows=[];
    for(let v=0,n=r.next();n-->0;){
      v+=r.next();
      dict.push(v);
    }
    let prev=[];
    for(let n=p.clauses;n-->0;){
      const h=r.next(),z=r.next(),row=prev.slice(0,h);
      need(h<=prev.length&&z>0,'clause prefix');
      for(let i=0,v=row.at(-1)??0;i<z;i++){
        v+=r.next();
        row.push(v);
      }
      rows.push(row.map(k=>dict[k]));
      prev=row;
    }
    need(!r.has()&&rows.length===73237,'historical extent');
    return rows;
  }
  const historical=historicalClauses,proof=proofClauses;
  const orig=inputs.old,corpus=[historical(orig),orig.separate_later_clauses.literal_sets,proof(inputs.triangles),inputs.stage31.direction_pair_incompatibilities.clauses],dic=new Map;
  function insert(k,c){
    if(!dic.has(k))dic.set(k,[]);
    dic.get(k).push(c)
  }
  for(let s=0;s<corpus.length;s++)for(let i=0;i<corpus[s].length;i++){
    const a=corpus[s][i];
    if(a.some(no))continue;
    for(const c of a)insert(c,[s,i,a]);
  }
  const bPairs=[inputs.p0,inputs.p1],idx=G.bank;
  const signRows=[...bank.keys()].filter(k=>k.startsWith(mark+':')),scope=new Set;
  const param=record.keys.map(k=>bank.get(k));
  for(const t of [...param,...signRows.map(k=>bank.get(k))])for(const [d,x]of t)scope.add(code(d,x));
  for(let d=1;d<N;d++)if(D[d]>=0)scope.add(code(d,D[d]));
  const canon=c=>code(c/N|0,c%N),horns=inputs.edges.edges.flatMap(([a,bs])=>bs.map(b=>[canon(a),canon(b)])).concat(inputs.stage31.world_conditioned_new_implications.map(x=>[x.antecedent,x.consequent]));
  for(const [a,b]of horns){
    scope.add(a);
    scope.add(b)
  }
  for (let j=0;j<2;j++){
    const o=bPairs[j],bytes=codec.decode(o.packed_base64??o.leb128_base64);
    let p=0,n=0,a=0,b=0;
    function get(){
      let v=0;
      for(let i=0;i<5;i++){
        const k=bytes[p++];
        v+=(k&127)*128**i;
        if(k<128)return v
      }
      throw Error('LEB')
    };
    function push(x,y){
      if(scope.has(x)&&scope.has(y)&&!no(x)&&!no(y)){
        let q=[4+j,n,[x,y]];
        insert(x,q);
        insert(y,q)
      }
      a=x;
      b=y;
      n++
    }
    if(!j)while(p<bytes.length){
      const x=a+get(),count=get();
      for(let i=0,y=0;i<count;i++){
        y+=get();
        push(x,y)
      }
    }
    else while(p<bytes.length){
      const d=get();
      push(a+d,(d?0:b)+get())
    }
    need(n===(o.count??o.rows),'pair size')
  }
  const bare=[];
  for(let d=1;d<N;d++)if(D[d]>=0)bare.push(code(d,D[d]));
  const K=new Set([...bare,...param.flatMap(h=>h.map(x=>code(...x)))]),result=[];
  function forHost(key){
    const table=bank.get(key),signs=new Set([...K,...table.map(x=>code(...x))]),inferred=[];
    for(let more=true;more;){
      more=false;
      for(const [i,h]of horns.entries())if(signs.has(h[0])&&!signs.has(h[1])){
        signs.add(h[1]);
        inferred.push(i);
        more=true
      }
    }
    for(const c of signs)if(no(c))return {
      reason:'negative',c,inferred
    };
    for(let i=0;i<param.length;i++){
      const h=param[i],common=table.filter(([d,t])=>h.some(x=>x[0]===d));
      if(common.length===13&&common.every(([d,t])=>h.some(p=>p[0]===d&&p[1]===t)))continue;
      if(common.length>=2)return {
        reason:'vector_intersection',source:record.keys[i],axes:common.slice(0,2).map(x=>x[0])
      };
      const hit=common.find(([d,t])=>t!==0||h.find(x=>x[0]===d)[1]!==0);
      if(hit)return {
        reason:'common_nonshort',source:record.keys[i],axis:hit[0]
      };
    }
    const line=new Map;
    for(const c of signs){
      const t=c%N;
      for(const d of arms(c/N|0,t)){
        const old=line.get(d);
        if(old!==undefined&&old!==t)return {
          reason:'signed_clash',d,totals:[old,t],inferred
        };
        line.set(d,t);
      }
    }
    const shorts=[...line].filter(x=>x[1]===0).map(x=>x[0]).sort((a,b)=>a-b),ss=new Set(shorts);
    for(let i=0;i<shorts.length;i++)for(let j=0;j<i;j++){
      for(const x of [rep[add(shorts[i],shorts[j])],rep[sub(shorts[i],shorts[j])]])if(x>shorts[i]&&ss.has(x))return {
        reason:'short_cap',axes:[shorts[j],shorts[i],x],inferred
      };
    }
    for(const c of signs)for(const [s,i,lits]of dic.get(c)??[])if(lits.every(x=>signs.has(x)))return {
      reason:'clause',source:s,ordinal:i,lits,inferred
    };
    return null;
  }
  for(const key of signRows){
    result.push([key,forHost(key)])
  }
  return {
    fixed:record.keys,required_support:mark,domain:signRows.length,rejected:result.filter(x=>x[1]),survivors:result.filter(x=>!x[1]).map(x=>x[0])
  };
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const [markText,...keys]=process.argv.slice(2),mark=Number(markText);
  if(!Number.isInteger(mark)||mark<0||mark>=36||keys[0]!=='7:1351'||
      keys.length<3||keys.some(k=>!/^\d+:\d+$/.test(k))) {
    throw Error('Usage from the repo root: node enumerate-required-native.mjs <mark> 7:1351 19:ID 24:ID [mark:ID ...]');
  }
  const inputs=loadInputs(process.cwd()), frame=geometry(inputs,codec);
  console.log(JSON.stringify(enumerate(inputs,frame,{keys},mark)));
}
