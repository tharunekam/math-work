import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {prepareMarkedEvidence,verifyRecord} from '../fragment-intersection/verify-fragment-contradiction.mjs';

export function prepareAugmented(k){
 const E=prepareMarkedEvidence(k),r=JSON.parse(readFileSync(new URL('../primary-'+k+'-physical-delta.json',import.meta.url)));
 const sha=a=>createHash('sha256').update(a).digest('hex');
 const delta=Buffer.from(r.delta_base64,'base64');if(sha(delta)!==r.delta_sha256)throw Error('Delta checksum');
 let prev=-1,n=0,m=1;
 for(const byte of delta){n+=(byte&127)*m;if(byte&128){m*=128;continue;}const i=prev+1+Math.floor(n/2),flag=1+(n&1);if(i>=E.bare.length||E.bare[i])throw Error('Nonincremental physical cell');E.bare[i]=flag;if(flag===1)E.positives[Math.floor(i/2187)].push(i%2187);prev=i;n=0;m=1;}
 if(m!==1||sha(E.bare)!==r.flags_sha256)throw Error('Augmented membership hash');
 const raw=new Uint8Array(597872),{N,add,sub,rep}=E.G;
 for(let f=0;f<E.positives.length;f++){const X=E.positives[f],outside=[];X.sort((a,b)=>a-b);
  for(let i=0;i<N;i++)if(E.bare[N*f+i]===2)outside.push(i);
  for(let i=1;i<X.length;i++)for(let j=0;j<i;j++){const a=X[j],b=X[i],d=rep[sub(a,b)],s=add(a,b);
    for(const z of outside){const t=add(s,z),y=N*d+t;if(raw[y>>3]>>(y&7)&1)continue;for(const ax of [d,rep[add(d,t)],rep[sub(d,t)]]){const u=N*ax+t;raw[u>>3]|=1<<(u&7);}}}}
 if(sha(raw)!==r.signed_pair_exterior_sha256)throw Error('Signed pairs and exteriors differ');
 E.physicalNegative=raw;E.negative=Uint8Array.from(E.negative,(v,i)=>v|raw[i]);E.ledger_sha256=r.flags_sha256;return E;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const env=new Map();for(const file of process.argv.slice(2)){const rec=JSON.parse(readFileSync(file));if(!env.has(rec.primary_template))env.set(rec.primary_template,prepareAugmented(rec.primary_template));const E=env.get(rec.primary_template);
 if(rec.partial_geometry!==E.ledger_sha256)throw Error('Certificate uses a different primary physical state');console.log(JSON.stringify({primary:rec.primary_template,index:rec.native_index,...verifyRecord(E,rec)}));}
}
