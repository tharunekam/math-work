import fs from 'node:fs';
import zlib from 'node:zlib';
import {enumerateRectangles} from './exact_rectangles.mjs';

const [start,count,parents]=process.argv.slice(2).map(Number);
const families=[
 [109,115,116,117,118,119,120,121,122,139,140,141,142,152,164,165],
 [105,110,114,123,127,130,146,147,151,153,162,163,171,176,177,178],
 [179,180,181,184,185,187,188,193,201,203,204,205,206,208,210,212],
 [214,216,220,222,225,228,232,235,236,237,239,240,252,257,266,277]
];
const kinds=families[parents],targets=kinds.flatMap(k=>[[k,k+1],[k+1,k]]);
const previous=new Set(JSON.parse(zlib.gunzipSync(fs.readFileSync('old-rule-keys-through100.json.gz'))).map(([k,v])=>k+','+v));
const reps=JSON.parse(fs.readFileSync('topology-representatives.json','utf8')),sorted=reps.map((r,i)=>[i,r]).sort((a,b)=>a[1][4].length-b[1][4].length||a[0]-b[0]).slice(start,start+count);
const positive=new Map(),existing=new Set(),controls=[],capped=[];let verified=0;
for(const [rep,[path,blob,loc,s,board]] of sorted){
 const poses=board.map(v=>v.slice(1)),check=rep%19===0&&board.every(v=>v[0]<=100)&&poses.length<=24;
 const method={
   has(id,labels){
     const [w,h]=id.split(',').map(Number);if(w===h)return false;
     const k=Math.min(w,h),leaf=labels.split(',').reduce((m,v)=>m|(1n<<BigInt(Number(v)-1)),0n).toString(16);
     return positive.has(k+','+leaf)||existing.has(k+','+leaf);
   },
   add(id,labels,tiles){
     const [w,h]=id.split(',').map(Number);if(w===h)return;
     const k=Math.min(w,h),mask=tiles.reduce((v,t)=>v|(1n<<BigInt(t[0]-1)),0n).toString(16),key=k+','+mask;
     const signs=tiles.reduce((v,t,j)=>v|(t[3]>t[4]?(1n<<BigInt(j)):0n),0n);
     if(previous.has(key))existing.add(key);else if(!positive.has(key))positive.set(key,[k,mask,rep,w,h,signs.toString(16)]);
     verified++;
   }
 };
 const results=enumerateRectangles(poses,s,check?[...targets,[s,s]]:targets,method,50000);
 for(const r of results.rows)if(r[1]!==r[2])capped.push([rep,...r]);
 if(check){const i=results.rows.find(r=>r[0]===s+','+s);
   if(!i||i[1]===i[2]&&!results.originals.includes(s+','+s))throw Error('source sign failed '+rep);
   controls.push(rep);}
}
const output={range:[start,count],targetParents:kinds,scope:'All distinct leaves from 1 through 100, both outer orientations; pre-existing 130935 rules removed.',existing:existing.size,verified,capped,controls,rows:[...positive.values()]};
const dir='rectangular-results';fs.mkdirSync(dir,{recursive:true});
const name=dir+'/new-'+parents+'-'+String(start).padStart(4,'0')+'-'+count+'.json.gz';
fs.writeFileSync(name+'.tmp',zlib.gzipSync(JSON.stringify(output)+'\n',{level:3}));fs.renameSync(name+'.tmp',name);
console.log(JSON.stringify({start,count,parents,nativePositiveRows:positive.size,existing:existing.size,verified,caps:capped.length,controls:controls.length}));
