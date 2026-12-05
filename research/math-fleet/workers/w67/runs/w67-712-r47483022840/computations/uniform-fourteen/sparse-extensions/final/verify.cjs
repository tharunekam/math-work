'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib');
const base=process.argv[2]||__dirname, folder=path.join(base,'per-root'),manifest=JSON.parse(fs.readFileSync(path.join(base,'manifest.json')));
const hash=b=>crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const source=fs.readFileSync(path.join(base,'checker','order6-10.json.gz'));
if(hash(source)!==manifest.original_roster_oid)throw Error('input roster digest');
const roster=JSON.parse(zlib.gunzipSync(source)), expected=new Set(),seen=new Set(),levels={},classes={};
for(const e of [52,53,54])for(let id=0;id<roster['s9e'+e].length;id++)expected.add(e+'/'+id);
function readRow(r){
 const id=r.e+'/'+r.id;if(!expected.has(id)||seen.has(id)||r.n!==9||r.through!==14||r.hmin!==4||r.sym!==true)throw Error('manifest scope or duplicate '+id);
 seen.add(id);const numeric=x=>Number.isSafeInteger(x)&&x>=0;
 if(!numeric(r.rawAssignments)||!numeric(r.assignmentNodes)||r.assignmentNodes<1||!numeric(r.groupOrder)||r.groupOrder<1)throw Error('malformed root '+id);
 classes[r.e]=(classes[r.e]||0)+1;
 if(!Array.isArray(r.witnesses)||r.witnesses.length)throw Error('terminal witness '+id);
 if(r.rawAssignments!==0&&!(r.levels[9]?.bases>0))throw Error('missing root level '+id);
 for(const [k,s] of Object.entries(r.levels)){
   if(![9,10,11,12,13,14].includes(+k)||!Object.keys(s).every(f=>['bases','directions','children','terminal'].includes(f)))throw Error('bad level');
   const z=levels[k]??={bases:0,directions:0,children:0,terminal:0};
   for(const f of Object.keys(z)){if(!numeric(s[f]))throw Error('bad counter '+id);z[f]+=s[f];}
   if(s.terminal||+k===14&&s.bases)throw Error('unresolved or positive terminal '+id);
   if(+k>9&&s.bases>(r.levels[+k-1]?.children||0))throw Error('unexplained child '+id);
 }
}
for(const [file,oid]of Object.entries(manifest.result_files)){
 if(!/^n9-e(?:52|53|54)-\d{4}-\d{4}\.jsonl$/.test(file))throw Error('bad filename');
 const bytes=fs.readFileSync(path.join(folder,file));if(hash(bytes)!==oid)throw Error('blob digest '+file);
 const fields=/e(\d+)-(\d+)-(\d+)/.exec(file).slice(1).map(Number),lines=bytes.toString('utf8').trimEnd().split('\n');
 if(lines.length!==fields[2]-fields[1])throw Error('incomplete range '+file);
 lines.forEach((line,k)=>{const r=JSON.parse(line);if(r.e!==fields[0]||r.id!==fields[1]+k)throw Error('mismatching row '+file);readRow(r);});
}
if(seen.size!==expected.size)throw Error('unresolved parents: '+(expected.size-seen.size));
console.log(JSON.stringify({complete:true,classes,levels},null,2));
