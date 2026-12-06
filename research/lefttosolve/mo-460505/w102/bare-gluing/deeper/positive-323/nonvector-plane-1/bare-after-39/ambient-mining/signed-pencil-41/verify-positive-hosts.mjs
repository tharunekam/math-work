import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {prepare} from '../../screen-bare-p1.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';

const dir=dirname(fileURLToPath(import.meta.url)),read=f=>JSON.parse(readFileSync(join(dir,f)));
const T=readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const roster=read('nonnative-1170-carriers.json'),packet=read('positive-pair-host-screen.json'),c=prepare(),N=2187;
const requireValue=(v,m)=>{if(!v)throw Error(m);};
const H=signedPhysicalProjection({graph:{A:c.A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
requireValue(createHash('sha256').update(H.flags).digest('hex')===packet.physical_sha256,'conditional flags mismatch');
function plus(x,y){let z=0;for(const n of [1,3,9,27,81,243,729])z+=n*((Math.floor(x/n)+Math.floor(y/n))%3);return z;}
const minus=(x,y)=>plus(x,plus(y,y)),rep=x=>Math.min(x,plus(x,x)),axis=(x,y)=>rep(minus(x,y));
const axes=Array.from({length:26},(_,i)=>i+1).filter(x=>rep(x)===x),models=new Map(),label=(s,r)=>s+'/'+r;
for(const row of roster.nonnative_hosts){
 const a=row.basis,pts=[];
 for(let j=0;j<27;j++){let p=0;for(let k=0;k<3;k++)for(let n=0;n<Math.floor(j/(3**k))%3;n++)p=plus(p,a[k]);pts.push(p);}
 const dirs=axes.map(i=>rep(pts[i]));
 for(const id of row.template_ids){
  const D=new Map(c.initial);for(const e of [41,1141,1211])D.set(e,1170);
  for(let j=0;j<13;j++){const d=dirs[j],t=pts[T[id][j]];requireValue(!D.has(d)||D.get(d)===t,'incompatible candidate signed assignment');D.set(d,t);}
  const key=label(row.rref_index,id);requireValue(!models.has(key),'duplicate input');models.set(key,D);
 }
}
if(models.size!==1542)throw Error('input size');
const seen=new Set();let joins=0;
for(const w of packet.rejected){
 const key=label(w.space,w.row),D=models.get(key);requireValue(D&&!seen.has(key),'unrecognized input');seen.add(key);
 const points=new Set(H.rows[w.plane]);
 for(const [x,y,z,d,t]of w.steps){requireValue(x!==y&&points.has(x)&&points.has(y)&&!points.has(z),'bad coordinate premise');requireValue(axis(x,y)===d&&D.get(d)===t&&minus(t,plus(x,y))===z,'invalid signed third');points.add(z);joins++;}
 if(w.end[0]==='exterior')requireValue(H.flags[N*w.plane+w.end[1]]===2&&points.has(w.end[1]),'no exterior witness');
 else requireValue(w.end[0]==='capacity'&&points.size>=28,'no capacity witness');
}
for(const [s,r]of packet.kept){const key=label(s,r);requireValue(models.has(key)&&!seen.has(key),'overlapping or out-of-scope survivor');seen.add(key);}
requireValue(seen.size===1542&&packet.rejected.length===315&&packet.kept.length===1227&&joins===3367,'incomplete coverage');
console.log(JSON.stringify({input:models.size,rejected:packet.rejected.length,unclassified:packet.kept.length,checked_signed_joins:joins}));
