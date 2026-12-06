import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {gzipSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {bisect,exactJSON,hash,replay,policyBound} from './replay.mjs';

const dir=path.dirname(fileURLToPath(import.meta.url));
const root=path.resolve(dir,'../../../../../..');
const spec=JSON.parse(fs.readFileSync(path.join(dir,'request.json'),'utf8'));
const actual=spawnSync('git',['-C',root,'rev-parse','HEAD'],{encoding:'utf8'});
assert.equal(actual.status,0);
const revision=actual.stdout.trim();
if(process.env.GITHUB_SHA)assert.equal(revision,process.env.GITHUB_SHA);
function bound(pin){
 const p=path.resolve(root,pin.path),buf=fs.readFileSync(p),actual=hash(buf);
 assert.equal(actual.git_blob,pin.git_blob,pin.path);
 if(pin.bytes!==undefined)assert.equal(actual.bytes,pin.bytes,pin.path);
 if(pin.sha256)assert.equal(actual.sha256,pin.sha256,pin.path);
 return buf.toString('utf8');
}
const poly=JSON.parse(bound(spec.polytope)),tri=JSON.parse(bound(spec.triangulation)).simplices;
const edges=poly.graphs.find(g=>g.key===poly.target).edges;
assert.equal(poly.target,735071281600);
const verifyOnly=process.argv.includes('--verify-only');
const val=(flag,fallback)=>{const x=process.argv.indexOf(flag);return x<0?fallback:process.argv[x+1]};
const out=path.resolve(val('--output','result'));
const resumeDir=val('--resume',null);
fs.mkdirSync(out,{recursive:true});
const trees=new Map(),sources=new Map(),bases=new Map(),points=new Map(),costs={},completed=new Set();
for(const n of spec.roots){
 const rec=spec.inputs[n],base=rec.original?exactJSON(bound(rec.original))[n]:{pending:true};
 const seed=rec.seed?exactJSON(bound(rec.seed))[n]:base;
 const vertices=tri[n].map(i=>poly.vertices[i].map(x=>x*256));
 const seedStats=replay(seed,vertices,edges,base);
 let t=seed;
 if(resumeDir){const r=path.join(resumeDir,'root-'+n+'.json');if(fs.existsSync(r)){
   const next=exactJSON(fs.readFileSync(r,'utf8'))[n];replay(next,vertices,edges,seed);t=next;
 }}
 trees.set(n,t);bases.set(n,structuredClone(seed));points.set(n,vertices);
 sources.set(n,{original:rec.original,seed:rec.seed,initial:seedStats});
 costs[n]={queries:0,timeouts:0,generatedLeaves:0,generatedSplits:0,errors:0};
}
const short=x=>JSON.stringify(x)+'\n';
function save(n) {
 const tree=trees.get(n),verified=replay(tree,points.get(n),edges,bases.get(n));
 const content=Buffer.from(short({[n]:tree})),filename='root-'+n+'.json';
 fs.writeFileSync(path.join(out,filename),content);
 const record={root:n,source:revision,original:sources.get(n),...costs[n],...verified,...hash(content)};
 fs.writeFileSync(path.join(out,'root-'+n+'-receipt.json'),short(record));
 if(record.complete)completed.add(n);
 return record;
}
function frontier(tree,p,list,path=''){
 if(tree.policies)return;
 if(tree.children){const c=bisect(p,...tree.edge);frontier(tree.children[0],c[0],list,path+'0');frontier(tree.children[1],c[1],list,path+'1');return}
 list.push({tree,p,path});
}
function edgeFor(p,hint){
 const choices=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(p[i].every((x,k)=>(x+p[j][k])%2===0)){
    let length=p[i].reduce((s,x,k)=>s+Math.abs(x-p[j][k]),0);
    if(length)choices.push([i,j,length]);
 }
 if(hint&&choices.some(([i,j])=>i===hint[0]&&j===hint[1]))return hint;
 choices.sort((a,b)=>b[2]-a[2]);return choices.length?choices[0].slice(0,2):null;
}
function seedFor(n,path,phase,tries){let x=(n+1729)>>>0;for(const c of path)x=(Math.imul(x,16777619)^c.charCodeAt(0))>>>0;return(x+104729*phase+9176*tries)>>>0}
if(!verifyOnly){
 const maximum=Date.now()+spec.totalSeconds*1000;
 outer: for(const [phase,plan]of spec.rounds.entries()){
  const active=spec.roots.filter(n=>!completed.has(n));
  if(plan.limit){const priority=new Map(active.map(n=>{const r=save(n);return [n,(Number(r.open_volume[0])/Number(r.open_volume[1]))*Math.sqrt(r.pending)]}));active.sort((a,b)=>priority.get(a)-priority.get(b)||a-b)}
  for(const n of active.slice(0,plan.limit||active.length)){
  if(Date.now()+3000>=maximum)break outer;if(completed.has(n))continue;
  const until=Math.min(maximum,Date.now()+plan.seconds*1000),attempted=new Set();
  while(Date.now()+2500<until){
   let f=[];frontier(trees.get(n),points.get(n),f);
   f=f.filter(r=>!attempted.has(r.path)&&r.path.length<=spec.maxDepth).sort((a,b)=>(a.tree.tries||0)-(b.tree.tries||0)||a.path.length-b.path.length||a.path.localeCompare(b.path));
   if(!f.length)break;
   const {tree,p,path:address}=f[0];attempted.add(address);
   const tries=tree.tries||0,seed=seedFor(n,address,phase,tries);
   const timeout=Math.floor(Math.min(1000*plan.querySecs,until-Date.now()-750));
   if(timeout<1500)break;
   const child=spawnSync(process.execPath,[path.join(dir,'price.mjs')],{input:JSON.stringify({points:p,edges,iterations:plan.iterations,seed}),encoding:'utf8',timeout,killSignal:'SIGKILL',maxBuffer:4194304});
   costs[n].queries++;tree.tries=tries+1;
   if(child.error?.code==='ETIMEDOUT'){tree.pending=true;costs[n].timeouts++;continue}
   if(child.status!==0){costs[n].errors++;throw Error('Pricing error in '+n+'/'+address+': '+(child.stderr||String(child.error)))}
   const res=JSON.parse(child.stdout);
   if(res.policies){policyBound(p,res.policies,edges);for(const k of Object.keys(tree))delete tree[k];tree.policies=res.policies;costs[n].generatedLeaves++}
   else {const edge=edgeFor(p,res.edge);
    if(!edge||address.length>=spec.maxDepth){tree.pending=true;continue}
    for(const k of Object.keys(tree))delete tree[k];tree.edge=edge;tree.children=[{pending:true},{pending:true}];costs[n].generatedSplits++;
   }
  }
  const record=save(n);
  console.log('ROUND',phase,n,JSON.stringify({pending:record.pending,new:record.generatedLeaves,complete:record.complete,seconds:plan.seconds}));
 }
 }
}
const summaries=[];
for(const n of spec.roots){
 const x=save(n);summaries.push(x);
 const raw=fs.readFileSync(path.join(out,'root-'+n+'.json')),gz=gzipSync(raw,{level:9});
 if(!verifyOnly){console.log('BEGIN W160 TREE',n,raw.length,x.sha256,gz.length);
 console.log(gz.toString('base64'));
 console.log('END W160 TREE',n);}
}
fs.writeFileSync(path.join(out,'ledger.json'),JSON.stringify({source:revision,root_count:spec.roots.length,complete:[...completed].sort((a,b)=>a-b),summaries},null,2)+'\n');
console.log('FINAL',JSON.stringify({completed:[...completed].sort((a,b)=>a-b),new_exact_leaves:summaries.reduce((s,x)=>s+x.generatedLeaves,0)}));
