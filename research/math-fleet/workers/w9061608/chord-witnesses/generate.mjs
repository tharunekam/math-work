import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,out]=process.argv.slice(2),order=Number(which);
if(!out||![3,13].includes(order))throw Error('usage: node generate.mjs W402_DIRECT_DIR 3|13 OUTPUT_LEAN');
const base=pathToFileURL(resolve(dir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
function localProof(order,source,verifyDirect,unpackWire,expandBank,fromBase64) {
 const nodes=[],parents=[], visits=[];
 const rank=bits=>{let n=0;for(;bits;bits&=bits-1)n++;return n;};
 function add(id,g,marks,payload){
  if(id!==nodes.length)throw Error('nonsequential node');
  const count=g.reduce((n,row)=>n+rank(row),0)/2;
  const depth=count+rank(marks)-(order-1);
  if(depth>parents.length)throw Error('unterminated DFS transition');
  parents.length=depth;
  if(depth){const p=nodes[parents[depth-1]];if(p.prior!==undefined)throw Error('copy has children');p.children.push(id);}
  let edges=0n;g.forEach((bits,i)=>{edges|=BigInt(bits)<<BigInt(22*i);});
  nodes.push({id,size:g.length,edges:'0x'+edges.toString(16),marks,children:[],...payload});
  parents.push(id);
 }
 verifyDirect(order,unpackWire(fromBase64(source.wire)),expandBank(order,fromBase64(source.bank)),{
   pivot(id,u,g,m,paths){add(id,g,m,{pivot:u,paths});},
   reuse(id,prior,old,_oldMarks,g,marks,image){
     if(old.length!==image.length)throw Error('image arity');
     let word=0n;image.forEach((v,i)=>{word|=BigInt(v)<<BigInt(5*i);});
     add(id,g,marks,{prior,word:'0x'+word.toString(16)});
   }
 });
 function post(i){for(const c of nodes[i].children)post(c);visits.push(i);}
 post(0);
 const seen=new Set;
 for(const i of visits){const node=nodes[i];if(node.prior!==undefined&&!seen.has(node.prior))throw Error('circular donor');seen.add(i)}
 if(seen.size!==nodes.length)throw Error('unreachable node');
 const suffix=String(order).padStart(2,'0');
 const name='W402.LongestPath.Fixed.LocalCertificate.Order'+suffix;
 const parts=['import LocalRules','','namespace '+name,'open W402.LongestPath.Fixed.LocalCertificate',''];
 for(const n of nodes)parts.push('private def board'+n.id+' : PackedBoard := ⟨'+n.size+', '+n.edges+', '+n.marks+'⟩');
 parts.push('');
 for(const i of visits){
   const n=nodes[i];
   parts.push('set_option maxRecDepth 10000 in','private theorem excluded'+i+' : Excluded '+order+' board'+i+' :=');
   if(n.prior!==undefined)parts.push('  copy '+order+' board'+n.prior+' board'+i+' '+n.word+' (by decide +kernel) excluded'+n.prior);
   else{
     const kids='['+n.children.map(i=>'board'+i).join(', ')+']';
     const proofs=n.children.reduceRight((tail,c)=>'⟨excluded'+c+', '+tail+'⟩','trivial');
     parts.push('  split '+order+' board'+i+' ⟨'+n.pivot+', by decide⟩ '+JSON.stringify(n.paths)+' (by decide +kernel)',
       '    '+kids+' (by rfl) '+proofs);
   }
 }
 parts.push('', 'theorem root_excluded : Excluded '+order+' (PackedBoard.pack (pathDiagram '+order+')) := by',
   '  have root : PackedBoard.pack (pathDiagram '+order+') = board0 := by rfl','  rw [root]','  exact @excluded0','','end '+name,'');
 return {directNodes:nodes,source:parts.join('\n'),nodes:nodes.length,copies:nodes.filter(x=>x.prior!==undefined).length,
   pivots:nodes.filter(x=>x.pivot!==undefined).length,uniqueBoards:new Set(nodes.map(n=>n.size+'/'+n.edges+'/'+n.marks)).size,
   maxChildren:Math.max(...nodes.map(n=>n.children.length))};
}
function extractVetoes(order,data,verifyDirect,unpackWire,expandBank,fromBase64) {
 const records={},stats={order,pivots:0,geometricCandidates:0,allowed:0,rejected:0,length3:0,length7:0,length15:0,coordinates:0,bytesInLeanLists:0};
 const count=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 function path(g,start,target,d){
   const tail=[];
   function visit(u,seen,left){
     if(left===1){if(g[u]&(1<<target)){tail.push(target);return true;}return false;}
     let bits=g[u]&~(seen|(1<<target));
     while(bits){const bit=bits&-bits;bits-=bit;const v=31-Math.clz32(bit);tail.push(v);
       if(visit(v,seen|bit,left-1))return true;tail.pop();}
     return false;
   }
   return visit(start,1<<start,d)?tail:null;
 }
 verifyDirect(order,unpackWire(fromBase64(data.wire)),expandBank(order,fromBase64(data.bank)),{
   pivot(id,u,g,marks,paths){
     stats.pivots++;
     let danger=marks,ends=0;const n=g.length,deg=g.map(count);
     for(let i=0;i<n;i++)if(deg[i]>=4)danger|=1<<i;
     for(const p of paths)ends|=(1<<p[0])|(1<<p[p.length-1]);
     const vetoes=[],permitted=[];
     for(let v=0;v<n;v++){
       if(v===u||(g[u]&(1<<v))||(marks&(1<<v))||(deg[v]>=3&&(g[v]&danger))||(ends&(1<<u)&&v>=order)||(ends&(1<<v)&&u>=order))continue;
       stats.geometricCandidates++;let found=null;
       for(const d of [3,7,15])if(d<n){found=path(g,u,v,d);if(found)break;}
       if(!found){stats.allowed++;permitted.push(v);continue;}
       if(found.at(-1)!==v || new Set([u,...found]).size!==found.length+1)throw Error('non-simple veto');
       let prev=u;for(const w of found){if(!(g[prev]&(1<<w)))throw Error('missing veto edge');prev=w;}
       stats.rejected++;stats['length'+found.length]++;stats.coordinates+=found.length;vetoes.push(found);
     }
     stats.bytesInLeanLists+=JSON.stringify(vetoes).length;
     records[id]={vetoes,permitted};
   }
 });
 return {records,stats};
}
function certifyVetoChildren(nodes,records){
 let old=0,checks=0,marks=0,fresh=0;
 for(const n of nodes){
  if(n.prior!==undefined)continue;
  const targets=[];
  for(const id of n.children){
    const x=nodes[id];
    if(x.size===n.size+1){fresh++;continue;}
    if(x.marks!==n.marks){marks++;continue;}
    const delta=BigInt(n.edges)^BigInt(x.edges),u=n.pivot;
    const row=(delta>>BigInt(22*u)) & ((1n<<BigInt(n.size))-1n);
    if(!row||(row&(row-1n)))throw Error('nonunique edit');
    const v=row.toString(2).length-1;
    if(delta!==((1n<<BigInt(22*u+v))|(1n<<BigInt(22*v+u))))throw Error('extra graph edit');
    targets.push(v);old++;
  }
  if(JSON.stringify(targets)!==JSON.stringify(records[n.id].permitted))throw Error('child set mismatch at '+n.id);
  checks++;
 }
 return {checkedPivots:checks,keptOldEdges:old,confirmedMarks:marks,freshVertices:fresh};
}
function witnessSource(order,source,records){
 const suffix=String(order).padStart(2,'0');
 let changed=0;
 const out=source.replace('import LocalRules','import WitnessRoutes')
   .replaceAll('LocalCertificate.Order'+suffix,'LocalCertificate.WitnessOrder'+suffix)
   .replace(/^  split (\d+) board(\d+) (.+) \(by decide \+kernel\)$/gm,(_line,n,id,r)=>{
      if(Number(n)!==order||!records[id])throw Error('missing veto record '+id);
      changed++;
      return '  WitnessRoutes.split '+n+' board'+id+' '+r+' '+JSON.stringify(records[id].vetoes)+' (by decide +kernel)';
   });
 if(changed!==Object.keys(records).length)throw Error('veto case count');
 return out;
}
const data=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
const parameters=[order,data,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64')];
const local=localProof(...parameters),witnessed=extractVetoes(...parameters);
const checked=certifyVetoChildren(local.directNodes,witnessed.records);
const result=witnessSource(order,local.source,witnessed.records);
const digest=createHash('sha256').update(result).digest('hex');
const expected={"3":"afb57fca8a36326ea083644df044da0a0a6ac0c95296b29e375f694ba04e4bcb","13":"d9d16c120682d5db555d3101857bac575505edd5565fe515acdf3ed9c0749adf"};
if(digest!==expected[order])throw Error('unexpected witnessed proof SHA-256');
writeFileSync(out,result);
console.log(JSON.stringify({order,sha256:digest,bytes:Buffer.byteLength(result),checked,...witnessed.stats},null,2));
