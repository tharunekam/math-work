import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||![3,13].includes(order))throw Error('usage: node generate.mjs W402_DIRECT_DIR 3|13 OUT_LEAN');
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
 return {source:parts.join('\n'),nodes:nodes.length,copies:nodes.filter(x=>x.prior!==undefined).length,
   pivots:nodes.filter(x=>x.pivot!==undefined).length,uniqueBoards:new Set(nodes.map(n=>n.size+'/'+n.edges+'/'+n.marks)).size,
   maxChildren:Math.max(...nodes.map(n=>n.children.length))};
}
const data=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
const {source,...metadata}=localProof(order,data,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'));
const sha256=createHash('sha256').update(source).digest('hex');
const expected={"3":"fae02961aeba1b3bb286ea6c49b1c8399661516f7d3f36b00e52f3ae57c7bad2","13":"21922a667a7a6282ed97820664bb6159f3575bba4ce7c035fb7a3c1708736a61"};
if(sha256!==expected[order])throw Error('local proof generation hash');
writeFileSync(output,source);
console.log(JSON.stringify({...metadata,bytes:Buffer.byteLength(source),sha256},null,2));
