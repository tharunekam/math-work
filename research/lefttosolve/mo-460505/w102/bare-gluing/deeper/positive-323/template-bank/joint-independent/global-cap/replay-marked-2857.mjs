// Local, restartable replay. Use a fresh output folder; immutable existing
// science records from the checkout are validated and reused.
import {readFileSync,existsSync,mkdirSync,mkdtempSync,writeFileSync,renameSync,rmSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {ambient323} from './conditional-27-10-vector-hosts.mjs';
import {projectEnrichedSecondary} from './project-native-secondary-with-marked-plane.mjs';
import {projectMarkedThird} from './project-marked-third-native.mjs';
import {rebuildScopedNativeTables} from './rebuild-scoped-native-tables.mjs';
import {makeSeedFragments,growMandatoryFragments} from './native-71-intrinsic/multiple-fragment-hull.mjs';
import {sampleNativeData,verifyPhysicalSeedCertificate} from './native-1553-marked-physical/verify-coordinate-28-point.mjs';

const here=dirname(fileURLToPath(import.meta.url)),base=resolve(here,'../../..');
const parent='cf3f6ce8272b7f291115d7d5d9c4a29bf5be0a38';
const read=path=>JSON.parse(readFileSync(path,'utf8'));
const inflate=s=>new Uint8Array(inflateSync(Buffer.from(s,'base64')));
const sha=x=>createHash('sha256').update(x).digest('hex');
function assert(b,msg){if(!b)throw Error(msg);}

function independentlyGenerate(g,original){
  const init=makeSeedFragments(g,original,5);
  if(init.direct){
    const q=init.direct.seed.slice(),have=new Set(q),joins=[];
    for(let j=1;j<q.length&&q.length<28;j++)for(let i=0;i<j&&q.length<28;i++){
      const x=q[i],y=q[j],t=g.D[g.sub(x,y)];if(t<0)continue;const z=g.sub(t,g.add(x,y));if(have.has(z))continue;have.add(z);q.push(z);joins.push([x,y,z]);
    }
    return {type:'direct',seed:init.direct.seed,joins,points:q};
  }
  const levels=[init.hulls];
  for(let i=0;i<4;i++){
    const r=growMandatoryFragments(g,levels[i]);
    if(r.witness){
      function expand(level,index){const H=levels[level][index];if(H.source.kind!=='refined')return H;return {P:H.P,base:expand(level-1,H.source.base),operations:H.source.operations.map(p=>p.kind==='join'?p:{...p,donor:expand(level-1,p.fragment)})};}
      return {type:'glue',base:expand(i,r.witness.base),operations:r.witness.operations.map(p=>p.kind==='join'?p:{...p,donor:expand(i,p.fragment)}),points:r.witness.points};
    }
    if(!r.stats.added_points)break;levels.push(r.refined);
  }
  return null;
}

function physicalGeometry(temp){
  execFileSync(process.execPath,[join(base,'short-domain/reconstruct-1996-incidence-input.mjs'),temp],{stdio:'inherit'});
  const b=readFileSync(join(temp,'geometry.bin')),labels=readFileSync(join(temp,'labels.bin')),st=readFileSync(join(temp,'flags.bin'));
  assert(sha(b)==='2f5722dcfb1c631ee53742ddaefdfe3353d1049ab3eefd1c89738e4a3921600a','geometry SHA');
  assert(sha(labels)==='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981','incidence SHA');
  assert(sha(st)==='02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede','flag SHA');
  const g=ambient323(),N=g.n,D=new Int16Array(N),K=new Uint32Array(labels.length/4),pts=[];
  for(let i=0;i<N;i++)D[i]=b.readInt16LE(2*i);
  for(let i=0;i<K.length;i++)K[i]=labels.readUInt32LE(4*i);
  for(let i=3*N;i<b.length;){const n=b.readUInt16LE(i);i+=2;const P=[];for(let j=0;j<n;j++){P.push(b.readUInt16LE(i));i+=2;}pts.push(P);}
  assert(pts.length===3481&&K.length===N*pts.length,'physical geometry dimensions');
  return {...g,N,F:pts.length,D,K,st:new Uint8Array(st),pts};
}

function saved(file,fixed){
  if(!existsSync(file))return null;const r=read(file);
  assert(r.parent===parent&&JSON.stringify(r.fixed)===JSON.stringify(fixed)&&typeof r.outcome==='string','wrong or incomplete record '+file);return r;
}

function main(output,limit){
  mkdirSync(output,{recursive:true});const C=read(join(here,'native-short-equivalences-and-1996.json')).coordinate_catalogue;
  const original=read(join(here,'native-1553-marked-physical/complete-third-partition.json')).original_plane;
  const savedDir=join(here,'native-2857-marked-physical'),prior=read(join(savedDir,'full-pair.json')),[s,ids]=prior.narrowest;
  const remaining=ids.filter(id=>{const F=[[27,10],[19,2857],[s,id]],name='third-'+id+'.json';return !saved(join(savedDir,name),F)&&!saved(join(output,name),F);});
  if(!remaining.length){console.log(JSON.stringify({complete:ids}));return;}
  const temp=mkdtempSync(join(tmpdir(),'w102-2857-'));
  try{
    const g=physicalGeometry(temp),bare=new Uint8Array(g.N*g.F),originalState=new Uint8Array(bare.length);
    for(const i of[0,1150,2300,3450])bare.set(inflate(read(join(base,'short-domain/bare-physical-flags-'+i+'.json')).flags_zlib_base64),i*g.N);
    for(const i of[0,1000,2000,3000])originalState.set(inflate(read(join(here,'native-27-10-physical-931/shard-'+i+'.json')).zlib_base64),i*g.N);
    assert(sha(bare)==='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0','bare flags SHA');
    const root=read(join(here,'three-conditional-native-domains.json')).prefixes[0].fixed[0],record=read(join(here,'native-27-10-deep-19-080-088.json')).records.find(r=>r.support19===2857);
    const scope=read(join(here,'native-27-10-arc-pairs/secondary-2857.json')).surviving_original_rows,rows=rebuildScopedNativeTables(g,C,scope);
    const p=projectEnrichedSecondary(g,root,record,originalState,bare,rows,scope,sha);assert(p.physical&&sha(p.physical)===prior.source_physical_sha256&&JSON.stringify(p.narrowest)===JSON.stringify(prior.narrowest),'parent physical state differs');
    const horn=inflate(read(join(here,'native-27-10-single-line-horn-16-axis-audit.json')).new_conditional_signed_mask_zlib_base64);
    for(const id of remaining.slice(0,limit)){
      const F=[[27,10],[19,2857],[s,id]],cg=sampleNativeData(C,F),certificate=independentlyGenerate(cg,original);let r;
      if(certificate){const replay=verifyPhysicalSeedCertificate(cg,original,certificate);r={fixed:F,outcome:'28 distinct coplanar physical points',source:'915de48c983121c78e6da709de258dcd57629f38',independent_verifier:'5aa421ca8c1e4d6cd65da1f7e8a3ba3c429e8286',replay,certificate};}
      else{const row=rows[s].find(m=>m.id===id);r=projectMarkedThird(g,p,bare,[root,record.model,row],rows,p.signed_supports,[horn],sha);r.source='0c1139b3228b9b99743cc0e89b7ddc7ec34774f4';}
      r.parent=parent;const file=join(output,'third-'+id+'.json');const temporary=file+'.'+process.pid+'.tmp';writeFileSync(temporary,JSON.stringify(r)+'\n',{flag:'wx'});renameSync(temporary,file);console.log(JSON.stringify({id,outcome:r.outcome}));
    }
  }finally{rmSync(temp,{recursive:true,force:true});}
}
if(!process.argv[2])throw Error('usage: node replay-marked-2857.mjs output-directory [maximum-new-cases]');
const cap=process.argv[3]===undefined?23:Number(process.argv[3]);assert(Number.isInteger(cap)&&cap>0&&cap<=23,'case budget must be 1..23');main(resolve(process.argv[2]),cap);
