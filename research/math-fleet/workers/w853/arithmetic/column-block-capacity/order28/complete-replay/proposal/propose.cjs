'use strict';const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process');
const here=path.join(__dirname,'..'),repo=process.argv[2],word=process.argv[3]?.split(',').map(Number),max=Number(process.argv[4]||7000);if(!repo||!word?.length||!Number.isSafeInteger(max)||max<1)throw Error('node propose.cjs GIT_CHECKOUT PREFIX_CSV NODE_LIMIT');
const files={},dig=require(path.join(here,'digests.json'));for(const [name,oid] of Object.entries(dig))files[name]=cp.execFileSync('git',['-C',repo,'cat-file','blob',oid]).toString('utf8');
const normal=require(path.join(here,'loader'))(files),P=normal.get('./natural-normalized-21-169.json').rows.find(r=>r.order===28).permanent,ref=require(path.join(here,'exact-anchor.cjs')).enumerate(28,[0,2,1],normal.get('./sparse-inner-minors').minor);
const cutoff=require(path.join(here,'mix.cjs')).makeCut(ref,normal.get('./tangent').logBounds,P);
const code=fs.readFileSync(path.join(__dirname,'prefix-search-exact-reference.js'),'utf8'),moduleShim={exports:{}};
Function('module','require',code)(moduleShim,k=>k==='./exact-plane-runtime'?{cut:cutoff}:normal.get(k));
const p=moduleShim.exports.search(28,word[0],max,27,word,normal.energy),r=require(path.join(here,'mix.cjs')).mixed(p,normal,ref,P);
console.log(JSON.stringify({p,r}));