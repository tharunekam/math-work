import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import path from 'node:path';
const here=path.dirname(fileURLToPath(import.meta.url));
function locate(dir,filename){for(const e of readdirSync(dir,{withFileTypes:true})){const p=path.join(dir,e.name);if(e.isFile()&&e.name===filename)return p;if(e.isDirectory()){const f=locate(p,filename);if(f)return f;}}}
const problem=path.resolve(here,'../..');
const src=locate(problem,'verify_generic_norm_cover.mjs');if(!src)throw Error('genericCover source missing');
const {genericCover}=await import(pathToFileURL(src));
const rows=readFileSync(path.join(here,'expanded-fiber-records.jsonl'),'utf8').trim().split('\n').map(JSON.parse);
for(const {cover} of rows){const x=genericCover(cover.abc);if(JSON.stringify(x)!==JSON.stringify(cover))throw Error('fiber '+cover.abc);}
console.log(JSON.stringify({wholeFibers:rows.length,classes:rows.reduce((s,r)=>s+r.cover.classes.length,0)}));
