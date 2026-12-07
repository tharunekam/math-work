'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os'),cp=require('node:child_process'),sources=require('./sources.json'),goal=require('./result.json');
const where=process.env.W853_GIT_DIR||cp.execFileSync('git',['rev-parse','--absolute-git-dir'],{encoding:'utf8'}).trim();
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'order46-energy36-')),objects=path.join(tmp,'objects'),trees=new Map();fs.mkdirSync(objects);
function git(args){return cp.execFileSync('git',['--git-dir='+where,...args],{maxBuffer:256*1024*1024});}
function mount(id,dir){
 assert.match(id,/^[0-9a-f]{40}$/);fs.mkdirSync(dir,{recursive:true});let entries=trees.get(id);
 if(!entries){entries=git(['ls-tree','-z',id]).toString('utf8').split('\0').filter(Boolean).map(line=>{const match=/^(\d+) (blob|tree) ([0-9a-f]{40})\t([^/]+)$/.exec(line);assert.ok(match);return match.slice(1);});trees.set(id,entries);}
 for(const [mode,type,sha,name] of entries){assert.ok(name!=='.'&&name!=='..');const dst=path.join(dir,name);if(type==='tree'){mount(sha,dst);continue;}assert.ok(mode==='100644'||mode==='100755');const pinned=path.join(objects,sha+'-'+mode);if(!fs.existsSync(pinned))fs.writeFileSync(pinned,git(['cat-file','blob',sha]),{mode:parseInt(mode.slice(-3),8)});fs.linkSync(pinned,dst);}
}
function withCase(name,id,fn){const dir=path.join(tmp,name);mount(id,dir);try{fn(dir);}finally{fs.rmSync(dir,{recursive:true,force:true});}}
function run(dir,args=[]){cp.execFileSync(process.execPath,['run.js',...args],{cwd:dir,stdio:'inherit',env:{...process.env,W853_GIT_DIR:where}});}
function read(dir,p){return JSON.parse(fs.readFileSync(path.join(dir,p),'utf8'));}
const requested=process.argv.includes('--part')?process.argv[process.argv.indexOf('--part')+1]:'all';
const full=process.argv.includes('--full-inputs')||process.argv.includes('--full');
assert.ok(['all','primitive','upper','middle','sources'].includes(requested));
try{
 if(requested==='primitive'||requested==='all')withCase('primitive',sources.low,dir=>{run(dir);const s=read(dir,'scalar.json');assert.equal(s.n,46);assert.equal(s.L,36);assert.equal(Math.min(...s.local.failures.map(x=>x.rawMinimum)),206741);assert.equal(s.cuts.at(-1)[1],711643);});
 if(requested==='upper'||requested==='all')withCase('upper',sources.upper,dir=>{for(const [k,v]of Object.entries(sources.upperChildren))mount(v,path.join(dir,k));run(dir,['--full-inputs']);});
 if(requested==='sources'||requested==='all')withCase('stock-mask-union',sources.registry,dir=>run(dir));
 if(requested==='sources'||(requested==='all'&&full))for(const [k,v]of Object.entries(sources.checks))withCase('source-'+k,v,dir=>run(dir,['--full-inputs']));
 if(requested==='middle'||requested==='all')withCase('middle',sources.middle,dir=>{const h=read(dir,'hist.json'),idx=read(dir,'indices.json'),cells=read(dir,'data/surveyData.json');let at=640000,positive=0,minimum=Infinity;for(const c of cells){assert.equal(c.hi,at);assert.ok(c.lo<c.hi);at=c.lo;let raw=c.rhi;for(const [j,b]of c.bins.entries()){assert.equal(b.r1,raw);assert.ok(b.r0<=raw);raw=b.r0;assert.equal(b.pass,BigInt(b.price)*100000n>1193503045604n);if(b.pass){positive++;minimum=Math.min(minimum,b.price);}else{assert.equal(j,c.bins.length-1);assert.equal(c.candidateCap,b.r1);}}if(c.candidateCap===null)assert.equal(raw,c.rlo);}
 assert.equal(at,206741);assert.equal(positive,goal.signedBins);assert.equal(minimum,goal.minimumSigned);assert.equal(idx.length,goal.terminalSupports);assert.equal(h.reduce((s,v)=>s+v[2],0),goal.visits);assert.equal(h.reduce((s,v)=>s+v[3],0),goal.live);assert.equal(h.reduce((s,v)=>s+v[4],0),goal.finalVisits);run(dir);});
 console.log(JSON.stringify({order:46,L:36,part:requested,validatedSources:full,scope:goal.regions}));
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
