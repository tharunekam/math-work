import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname } from 'node:path';
import { fileURLToPath,pathToFileURL } from 'node:url';
import { inflateSync } from 'node:zlib';
const refs={
  "catalogue": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fixed-host-quotient.json",
    "a6ee9d3fe929d630e71eb7b9293447805d47759f"
  ],
  "bank": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json",
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e"
  ],
  "shards": [
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json",
      "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b"
    ],
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-1150.json",
      "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b"
    ],
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-2300.json",
      "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b"
    ],
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-3450.json",
      "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b"
    ]
  ],
  "overlay": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json",
    "4ce5ffc4c6e7b5269cca275a7d357322a0951f54"
  ],
  "extra": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/global-membership-1352.json",
    "c40f14dfc0a58461704dccf2946a32f274041a2a"
  ],
  "domain": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-domain-7751.json",
    "25abd8ada7675dfb2a5eaaa7f30c52e95ba5efca"
  ],
  "masks": [
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-665319.json",
      "45e06efcb1b0071555410dacc85189a5444df106"
    ],
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/vector-1297-57-shared-pencil-mask.json",
      "82fab383bdcaab3436e4825b4af8b9c6728a1054"
    ],
    [
      "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-1352-full-pair-exterior.json",
      "5b59b28491b639b8c7bf8ce6f4d3a82112b36728"
    ]
  ],
  "geometry": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/enumerate-required-native.mjs",
    "10febda23fa283a2c0a35159d824baf06e4c76ab"
  ]
};
export function loadEnvironment(){
  const here=dirname(fileURLToPath(import.meta.url));
  const root=execFileSync('git',['-C',here,'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
  const read=([p,c])=>execFileSync('git',['-C',root,'show',c+':'+p],{encoding:'utf8',maxBuffer:128*1024*1024});
  const json=r=>JSON.parse(read(r));
  const codec={inflate:(s,n)=>{const b=inflateSync(Buffer.from(s,'base64'));if(n!==undefined&&n!==b.length)throw Error('inflation size');return b;},decode:s=>Buffer.from(s,'base64'),sha256:b=>createHash('sha256').update(b).digest('hex')};
  const source=read(refs.geometry);if(codec.sha256(source)!=='f8248c2d35b7c7b5f1f1df98ef13c397c2b742994710434bf1ccc4801e06d8b8')throw Error('pinned native geometry source');
  const start=source.indexOf('export function geometry'),end=source.indexOf('export function enumerate');
  const physicalGeometry=new Function(source.slice(start,end).replace('export ','')+';return geometry')();
  const records=Object.fromEntries(Object.entries(refs).filter(([k])=>k!=='geometry').map(([k,v])=>[k,k==='masks'||k==='shards'?v.map(json):json(v)]));
  return prepare(records,codec,physicalGeometry);
}

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const [mark,...ancestors]=process.argv.slice(2);
  if(mark===undefined || !/^\d+$/.test(mark) || Number(mark)>35)throw Error('usage: node screen-required-1352.mjs MARK [SUPPORT:ID ...]');
  const fixed=['7:1352',...ancestors];if(fixed.some(k=>Number(k.split(':')[0])===Number(mark)) || new Set(fixed.map(k=>k.split(':')[0])).size!==fixed.length)throw Error('native choices must be on different supports');
  const G=loadEnvironment();for(const k of fixed){const [s,id]=k.split(':').map(Number);if(!G.nativeIds[s]?.includes(id))throw Error('invalid assigned table '+k);}
  const rows=G.nativeIds[Number(mark)].map(id=>[id,grade(G,[...fixed,mark+':'+id])]);
  console.log(JSON.stringify({fixed,required:Number(mark),rows}));
}

export function prepare(spec, codec, originalGeometry){
  function require(ok,msg){if(!ok)throw Error(msg);}
  const G=originalGeometry({bankdata:spec.bank,domain:spec.catalogue},codec);
  const {N,add,sub,opp,rep,bank,D}=G;
  const F=3481, flags=new Uint8Array(F*N);
  for(const s of spec.shards){const b=codec.inflate(s.flags_zlib_base64);require(codec.sha256(b)===s.sha256,'bare physical fragment bytes');flags.set(b,s.plane_start*N);}
  require(codec.sha256(flags)===spec.shards[0].full_sha256,'bare physical status table');
  for(const i of spec.overlay.new_exterior_indices){require(flags[i]!==1,'conflicting exterior');flags[i]=2;}
  for(const [tag,sign] of [['new_interior',1],['new_exterior',2]]){
    const entry=spec.extra[tag],b=codec.inflate(entry.zlib_base64,entry.uncompressed_bytes);
    require(codec.sha256(b)===entry.raw_sha256,'conditional membership bytes');
    let index=0,u=0,scale=1,count=0;
    for(const v of b){u+=(v&127)*scale;if(v&128){scale*=128;continue;}index+=u;require(flags[index]===0 || flags[index]===sign,'contradictory physical premise');flags[index]=sign;u=0;scale=1;count++;}
    require(scale===1 && count===entry.count,'membership delta length');
  }
  require(codec.sha256(flags)===spec.extra.complete_status_sha256,'full conditional ledger');
  const positives=Array.from({length:F},()=>[]);for(let i=0;i<flags.length;i++)if(flags[i]===1)positives[i/N|0].push(i%N);
  const domains=spec.domain.native_domains.find(x=>x.id_at_7===1352),bits=codec.decode(domains.raw_native_36x8192_LSB_base64);
  require(codec.sha256(bits)===domains.native_36x8192_sha256,'all conditional native identities');
  const nativeIds=Array.from({length:36},(_,s)=>{const ids=[];for(let i=1;i<8192;i++){const n=s*8192+i;if(bits[n>>>3]&(1<<(n&7)))ids.push(i);}require(ids.length===domains.final_mark_counts[s],'native domain count');return ids;});
  const bans=spec.masks.map((r,i)=>{const b=codec.inflate(r.bitmask_zlib_base64);require(b.length===597872 && codec.sha256(b)===r.bitmask_sha256,'signed inputs '+i);return b;});
  return {...G,F,flags,positives,nativeIds,bans,physicalSha:spec.extra.complete_status_sha256};
}

export function grade(G,hosts){
  const {N,add,sub,opp,rep,bank,flags,positives,bans}=G;
  const D=G.D.slice();const assigned=new Map(),tables=hosts.map(k=>{const row=bank.get(k);if(!row)throw Error('unknown native host '+k);return row;});
  for(const [h,row] of tables.entries())for(const [d,t] of row){
    const c=d*N+t,i=bans.findIndex(mask=>!!(mask[c>>>3]&(1<<(c&7))));
    if(i>=0)return {kind:'signed',host:hosts[h],cell:[d,t],input:i};
    if(D[d]>=0 && D[d]!==t)return {kind:'inconsistent',host:hosts[h],cell:[d,t],previous:D[d]};
    D[d]=D[opp[d]]=t;assigned.set(d,t);
  }
  for(let i=0;i<tables.length;i++)for(let j=0;j<i;j++){
    const A=new Map(tables[i]),common=tables[j].filter(([d])=>A.has(d));
    if(common.length===13 && common.every(([d,t])=>A.get(d)===t))continue;
    if(common.length>1 || common.some(([d,t])=>t!==0||A.get(d)!==0))return {kind:'host intersection',pair:[hosts[j],hosts[i]],common};
  }
  const short=[...assigned.entries()].filter(([d,t])=>!t).map(x=>x[0]),S=new Set(short);
  for(let i=0;i<short.length;i++)for(let j=0;j<i;j++){const a=short[i],b=short[j];
    for(const c of [rep[add(a,b)],rep[sub(a,b)]])if(S.has(c))return {kind:'cap',short:[a,b,c]};
  }
  for(let f=0;f<positives.length;f++){
    const P=positives[f].slice(),seen=new Set(P),trace=[];
    for(let j=1;j<P.length;j++)for(let i=0;i<j;i++){
      const x=P[i],y=P[j],d=rep[sub(x,y)],t=D[d];if(t<0)continue;
      const z=sub(sub(t,x),y);if(seen.has(z))continue;
      trace.push([x,y,d,t,z]);P.push(z);seen.add(z);
      if(flags[f*N+z]===2)return {kind:'exterior',fragment:f,joins:trace,outside:z};
      if(P.length>27)return {kind:'capacity',fragment:f,joins:trace,points:P};
    }
  }
  return {kind:'unresolved'};
}
