import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {contactEquations,recoverContactDiagram} from './wide-contact.mjs';

const here=path.dirname(fileURLToPath(import.meta.url));
const dir=process.argv[2]??here,range=process.argv[3]??'0000-1550';
const meta=JSON.parse(fs.readFileSync(path.join(dir,'frame-certificates-'+range+'.json'),'utf8'));
const sha=(d)=>crypto.createHash('sha256').update(d).digest('hex');
function archive(name){
  const a=meta.archives[name],data=zlib.gunzipSync(fs.readFileSync(path.join(dir,name)));
  if(data.length!==a.bytes||sha(data)!==a.sha256)throw Error('archive mismatch '+name);
  return JSON.parse(data);
}
const reps=Object.keys(meta.archives).filter(p=>p.startsWith('contact-topologies-')).sort().flatMap(archive);
const spectra=new Map();
const results={};
for(const side of [518,530,562,574]){
  const keys=new Set();let distinct=0;
  const filenames=Object.keys(meta.archives).filter(p=>p.startsWith('physical-'+side+'-')).sort();
  for(const name of filenames){
    for(const [rep,hex] of archive(name)){
      const original=reps[rep],s=original[3],p=original[4].map(t=>t.slice(1));
      if(!spectra.has(rep)){
        if(spectra.size>=32)spectra.delete(spectra.keys().next().value);
        spectra.set(rep,[contactEquations(p,s),contactEquations(p.map(([x,y,w,h])=>[y,x,h,w]),s)]);
      }
      const [x,y]=spectra.get(rep),m=BigInt('0x'+hex),n=p.length;
      if(m>>BigInt(n))throw Error('unexpected orientation bit');
      const signs=p.map((_,i)=>(m>>BigInt(i)&1n)?1n:-1n);
      const value=(row)=>row[n]*BigInt(side)+signs.reduce((t,e,j)=>t+e*row[j],0n);
      if(value(x.boundary)!==x.det*BigInt(side))throw Error('invalid outer width');
      const labels=x.short.map(row=>{const a=value(row)-x.det,div=2n*x.det;if(a<=0n||a%div)throw Error('non-oblong');return Number(a/div);});
      const board=recoverContactDiagram(p,s,side,labels,x,y);
      if(!board||board.some((t,j)=>BigInt(t[3]-t[4])!==signs[j]))throw Error('invalid geometry');
      const sorted=labels.slice().sort((a,b)=>a-b),key=sorted.join(',');
      if(keys.has(key))throw Error('duplicate multiset');keys.add(key);
      if(new Set(sorted).size===sorted.length)distinct++;
    }
  }
  const expected=meta.sides[side];if(keys.size!==expected.multisets||distinct!==expected.distinctLabelSets)throw Error('count mismatch');
  results[side]={physical:keys.size,distinct};
}
console.log(JSON.stringify(results));
