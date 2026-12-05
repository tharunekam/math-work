import {readFileSync,writeFileSync,mkdirSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';

function buildInvariantModules(trace) {
 const basis=[[1,0,0,0],[0,1,0,0],[0,0,4,0],[0,0,0,1]],nodes=[];
 const quad=a=>'⟨'+a.join(',')+'⟩';
 const title=s=>'InvariantSub'+String(s).padStart(3,'0'),decl=i=>'node'+String(i).padStart(4,'0');
 let next=0;
 function visit(v,D,depth){
  const id=next++,[op,...args]=trace[id];if(!['S','A','I','P','T'].includes(op))throw Error('unknown opcode');
  const c=quad([D,quad(v.map(w=>quad(w)))]);let children=[];
  if(op==='S'){
   const [i,j]=args;if(!(0<=i&&i<j&&j<4))throw Error('edge index');
   const t=v.map(w=>w.map(z=>z*2)),mid=v[i].map((x,k)=>x+v[j][k]),a=[...t],b=[...t];a[i]=mid;b[j]=mid;
   children=[visit(a,2*D,depth+1),visit(b,2*D,depth+1)];
  }
  const node={id,op,args,c,children,shard:Math.floor(nodes.length/96)};nodes.push(node);return node;
 }
 const root=visit(basis,4,0);
 if(next!==trace.length||root.id!==0)throw Error('trailing code');
 const count=nodes[nodes.length-1].shard+1,files={},imports={};
 function choice(op,a){if(op==='A')return 'Choice.average';if(op==='I')return '(Choice.heavy '+a[0]+')';if(op==='P')return '(Choice.policy '+a[0]+' '+a[1]+')';return '(Choice.transfer '+a[0]+' '+a[1]+')'}
 for(let s=0;s<count;s++){
  const part=nodes.filter(n=>n.shard===s),deps=new Set(['InvariantSubdivisionKernel']);let text='';
  for(const {id,op,args,c,children} of part){
   for(const ch of children)if(ch.shard!==s)deps.add(title(ch.shard));
   let rhs;if(op==='S')rhs='Covered.bisect _ '+args[0]+' '+args[1]+' rfl rfl '+decl(children[0].id)+' '+decl(children[1].id);
   else rhs='Covered.leaf _ '+choice(op,args)+' rfl';
   text+='theorem '+decl(id)+' : Covered '+c+' :=\n  '+rhs+'\n';
  }
  const name=title(s);imports[name]=[...deps].sort();
  files[name+'.lean']=imports[name].map(m=>'import '+m).join('\n')+
   '\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\nnamespace VegaInvariantSubdivision.Nodes\nopen VegaInvariantSubdivision\n\n'+text+
   '\nend VegaInvariantSubdivision.Nodes\n';
 }
 const last=title(root.shard);
 files['InvariantOriginalPartition.lean']='import '+last+'\n\nnamespace VegaInvariantSubdivision\n'+
   'theorem originalPartition : Covered root := Nodes.node0000\nend VegaInvariantSubdivision\n'+
   '#print axioms VegaInvariantSubdivision.originalPartition\n';
 imports.InvariantOriginalPartition=[last];
 return {files,imports,nodes:nodes.length,shards:count};
}

function verifyGeneratedTopology(files,rows) {
 const decls=new Map(),refs=new Map(),root='node0000';let leaves=0,internal=0;
 const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]),parseVertices=a=>Array.from({length:4},(_,i)=>a.slice(1+4*i,5+4*i));
 for(const [name,body] of Object.entries(files)){
  if(name==='InvariantOriginalPartition.lean')continue;
  if(/\b(sorry|axiom|unsafe|native_decide)\b/.test(body))throw Error('invalid proof construct');
  for(const m of body.matchAll(/^theorem (node\d+) : Covered ([^\n]+) :=\n  ([^\n]+)$/gm)){
   const id=m[1],cell=[...m[2].matchAll(/\d+/g)].map(x=>BigInt(x[0]));if(cell.length!==17||decls.has(id))throw Error('literal declaration');
   const rhs=m[3];let action;
   if(rhs.startsWith('Covered.bisect')){const n=rhs.match(/^Covered\.bisect _ ([0-3]) ([0-3]) rfl rfl (node\d+) (node\d+)$/);if(!n)throw Error('split');action=['S',Number(n[1]),Number(n[2]),n[3],n[4]];internal++}
   else {const n=rhs.match(/^Covered\.leaf _ (?:Choice\.(average)|\(Choice\.(heavy|transfer|policy) (\d+)(?: (\d+))?\)) rfl$/);if(!n)throw Error('leaf');action=[n[1]?'A':{heavy:'I',transfer:'T',policy:'P'}[n[2]],...n.slice(3).filter(x=>x!==undefined).map(Number)];leaves++}
   decls.set(id,{cell,action,source:name});
  }
 }
 const once=new Set(),trace=[];function walk(id,expected){
  const data=decls.get(id);if(!data||once.has(id)||!same(data.cell,expected))throw Error('root or child literal');once.add(id);
  const [op,i,j,l,r]=data.action;if(op!=='S'){trace.push(data.action);return}
  if(!(i<j))throw Error('unordered split');trace.push(['S',i,j]);
  const v=parseVertices(expected),mid=v[i].map((q,k)=>q+v[j][k]),scaled=v.map(x=>x.map(k=>2n*k)),a=[...scaled],b=[...scaled];a[i]=mid;b[j]=mid;
  for(const child of [l,r]){const source=decls.get(child).source;if(source!==data.source&&!files[data.source].includes('import '+source.slice(0,-5)+'\n'))throw Error('missing cross-shard import')}
  walk(l,[2n*expected[0],...a.flat()]);walk(r,[2n*expected[0],...b.flat()]);
 }
 walk(root,[4n,1n,0n,0n,0n,0n,1n,0n,0n,0n,0n,4n,0n,0n,0n,0n,1n]);if(once.size!==decls.size||internal+1!==leaves)throw Error('unreachable branches');
 return {trace,leaves,internal,declaredNodes:decls.size};
}

const readLocal=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const sha=t=>createHash('sha256').update(t).digest('hex');
const registry=JSON.parse(readLocal('native-partition-registry.json'));
const raw=readLocal('subdivision.json'),kernel=readLocal('InvariantSubdivisionKernel.lean');
const guard=readLocal('../../c00-sharpness/C00PrimitiveGuard.lean');
if(sha(raw)!==registry.subdivision_sha256||sha(kernel)!==registry.kernel_sha256||sha(guard)!==registry.original_guard_sha256)throw Error('source binding');
const pack=buildInvariantModules(JSON.parse(raw));
if(JSON.stringify(pack.imports)!==JSON.stringify(registry.imports)||pack.nodes!==registry.nodes||pack.shards!==registry.shards)throw Error('generated import graph');
const result=verifyGeneratedTopology(pack.files);
if(sha(JSON.stringify(result.trace)+'\n')!==registry.subdivision_sha256)throw Error('transcription');
if(Object.keys(pack.files).length!==Object.keys(registry.source_hashes).length)throw Error('source census');
for(const [f,t] of Object.entries(pack.files))if(sha(t)!==registry.source_hashes[f])throw Error('source '+f);
if(process.argv[2]){
 const out=process.argv[2];mkdirSync(out,{recursive:true});
 const files={'C00PrimitiveGuard.lean':guard,'InvariantSubdivisionKernel.lean':kernel,...pack.files};
 for(const [f,t] of Object.entries(files)){const path=join(out,f);if(existsSync(path)&&readFileSync(path,'utf8')!==t)throw Error('existing different source: '+path);if(!existsSync(path))writeFileSync(path,t);}
}
console.log(JSON.stringify({shards:pack.shards,typedNodes:result.declaredNodes,exactBranches:result.internal,closedLeafComparisons:result.leaves,traceSha256:registry.subdivision_sha256},null,2));
