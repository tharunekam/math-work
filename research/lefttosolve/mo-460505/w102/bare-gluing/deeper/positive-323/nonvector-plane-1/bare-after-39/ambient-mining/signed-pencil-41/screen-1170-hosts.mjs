import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {prepare} from '../../screen-bare-p1.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
const [folder,out]=process.argv.slice(2),input=JSON.parse(readFileSync(join(folder,'targeted-receipt.json'))),N=2187;
const c=prepare(),A=c.A,h=signedPhysicalProjection({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
const sha=b=>createHash('sha256').update(b).digest('hex');
if(sha(h.flags)!=='d1a75acc60f6a2901e1da38af2ef5f6451165b9f35016d6a2f1b097ae20267b5')throw Error('conditional flags changed');
const templates=readFileSync(join(folder,'templates.txt'),'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const localAxes=Array.from({length:26},(_,i)=>i+1).filter(x=>x===A.rep[x]),D=new Int16Array(N).fill(-1);
for(const [d,t] of c.initial)D[d]=t;for(const e of [41,1141,1211])D[e]=1170;
const occurs=Array.from({length:N},()=>[]);for(const [k,F] of h.rows.entries()){
 const axes=new Set();for(let i=1;i<F.length;i++)for(let j=0;j<i;j++)axes.add(A.axis(F[i],F[j]));for(const d of axes)occurs[d].push(k);
}
let tested=0;const rejected=[],kept=[],inside=new Uint8Array(N),stats={};
for(const r of input.nonnative_hosts){
 const pts=[0];for(let j=1;j<27;j++){const step=j%3?1:j%9?3:9;pts.push(A.plus(pts[j-step],r.basis[step===1?0:step===3?1:2]));}
 const axes=localAxes.map(a=>A.rep[pts[a]]),rows=r.template_ids;
 for(const row of rows){
  const signed=templates[row].map((v,i)=>[axes[i],pts[v]]),newdirs=[];let proof=null;
  for(const [d,t]of signed){if(D[d]!==-1){if(D[d]!==t)throw Error('root inconsistency');continue;}D[d]=t;newdirs.push(d);}
  const roots=new Set(newdirs.flatMap(d=>occurs[d]));
  for(const k of roots){
   const P=h.rows[k].slice(),n0=P.length,tr=[];
   inside.fill(0);for(const a of P)inside[a]=1;
   for(let i=1;i<P.length&&!proof;i++)for(let j=0;j<i;j++){
    const x=P[i],y=P[j],d=A.axis(x,y),t=D[d];if(t<0||i<n0&&!newdirs.includes(d))continue;
    const z=A.minus(t,A.plus(x,y));if(inside[z])continue;tr.push([x,y,z,d,t]);
    if(h.flags[k*N+z]===2){proof={plane:k,end:['exterior',z],steps:tr};break;}
    P.push(z);inside[z]=1;if(P.length>27){proof={plane:k,end:['capacity',P.length],steps:tr};break;}
   }
   if(proof)break;
  }
  for(const d of newdirs)D[d]=-1;
  if(proof){rejected.push({space:r.rref_index,row,...proof});stats[proof.end[0]]=(stats[proof.end[0]]??0)+1;}
  else kept.push([r.rref_index,row]);
  tested++;
 }
}
if(tested!==1542||new Set([...kept.map(q=>q.join()),...rejected.map(q=>[q.space,q.row].join())]).size!==1542)throw Error('incomplete table search');
const doc={specimen:323,primary:[41,1170],target_census_sha256:sha(readFileSync(join(folder,'targeted-receipt.json'))),physical_sha256:sha(h.flags),tested,rejected,kept,stats,surviving_spaces:[...new Set(kept.map(q=>q[0]))]};
writeFileSync(out,JSON.stringify(doc)+'\n');console.log(JSON.stringify({tested,stats,unclassified:kept.length,surviving_spaces:doc.surviving_spaces.length}));
