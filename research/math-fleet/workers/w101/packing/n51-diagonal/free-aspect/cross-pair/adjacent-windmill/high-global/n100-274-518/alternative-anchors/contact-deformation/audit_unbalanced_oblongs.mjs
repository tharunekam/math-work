import fs from 'node:fs';
import zlib from 'node:zlib';
import {enumerateUnbalanced} from './unbalanced_oblong.mjs';
const [first,count,lo,hi]=process.argv.slice(2).map(Number);
const rows=JSON.parse(fs.readFileSync('topology-representatives.json','utf8')).map((r,i)=>[i,r]).sort((a,b)=>a[1][4].length-b[1][4].length||a[0]-b[0]).slice(first,first+count);
const old=new Set(JSON.parse(zlib.gunzipSync(fs.readFileSync('old-rule-keys-through100.json.gz'))).map(([k,v])=>k+','+v));
const keep=new Map(),prior=new Set(),balanced=[],cases=[],caps=[];let active;
const accept={has(key){return prior.has(key)||keep.has(key);},add(key,[k,m,w,h,e]){
 if(old.has(key))prior.add(key);else keep.set(key,[k,m,active,w,h,e]);
}};
for(const [rep,[p,b,loc,s,tiles]] of rows){
 active=rep;const f=enumerateUnbalanced(tiles.map(t=>t.slice(1)),s,lo,hi,accept,60000);
 if(f.balanced){balanced.push(rep);continue;}
 if(f.candidates.some((v,j)=>v!==f.examined[j]))caps.push([rep,f.candidates,f.examined]);
 cases.push([rep,f.candidates,f.integer,f.physical]);
}
const d='unbalanced-results';fs.mkdirSync(d,{recursive:true});const target=d+'/all-'+lo+'-'+hi+'-'+String(first).padStart(4,'0')+'-'+count+'.json.gz';
fs.writeFileSync(target+'.tmp',zlib.gzipSync(JSON.stringify({range:[first,count],limits:[lo,hi],cases,balanced,caps,old:prior.size,rows:[...keep.values()]})+'\n',{level:3}));fs.renameSync(target+'.tmp',target);
console.log(JSON.stringify({first,count,balanced:balanced.length,capped:caps.length,complete:cases.length-caps.length,old:prior.size,newRules:keep.size}));
