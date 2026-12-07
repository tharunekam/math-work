import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
function genFrameKernel(result){
 const files=[],families={};const nsRoot='Erdos132.FramedDeck';
 function asWord(keys,edges){const w=[];for(let j=keys.length-1;j>=0;j--){let d=0;for(let i=0;i<j;i++)d=5*d+Number(edges[j*(j-1)/2+i]);w.push([keys[j],d]);}return w;}
 const hash=w=>w.reduceRight((a,[x,y])=>(a*4096n+BigInt(x))*65536n+BigInt(y),1n);
 function mk(rows){const map=new Map();const wordList=[];for(const [s,e]of rows){const w=asWord(s,e),key=w.slice(1),keyStr=JSON.stringify(key);wordList.push(w);
 if(!map.has(keyStr))map.set(keyStr,{key,tips:[]});const group=map.get(keyStr);if(group.tips.some(x=>x[0]===w[0][0]&&x[1]===w[0][1]))throw Error('duplicate aligned row');group.tips.push(w[0]);}
 const groups=[...map.values()].sort((a,b)=>hash(a.key)<hash(b.key)?-1:hash(a.key)>hash(b.key)?1:0);for(let i=1;i<groups.length;i++)if(hash(groups[i-1].key)===hash(groups[i].key))throw Error('ordering collision');
 const build=(from,to)=>{if(from===to)return null;const mid=(from+to)>>1;return {...groups[mid],l:build(from,mid),r:build(mid+1,to)};};return {tree:build(0,groups.length),groups:groups.length,words:wordList};}
 const fmtTip=t=>'('+t.join(',')+')',fmt=w=>'['+w.map(fmtTip).join(',')+']';
 const lean=(tree)=>tree===null?'.empty':'(.node '+fmt(tree.key)+' '+fmt(tree.tips)+' '+lean(tree.l)+' '+lean(tree.r)+')';
 const digestNames=Object.keys(result.records);for(let f=0;f<digestNames.length;f++){
 const tag=digestNames[f],family='Frame'+String.fromCharCode(65+f),ns=nsRoot+'.'+family,old=mk(result.records[tag].old),fresh=mk(result.records[tag].targets);let source='module\nprelude\npublic import FramedDeck\n@[expose] public section\nnamespace '+ns+'\n';const leaves=[],spines=[];
 function treeDefs(t,prefix,path,depth,graded){if(!t)return '.empty';const id=prefix+(path||'Root');if(depth===0){source+='def '+id+' : Tree := '+lean(t)+'\n';if(graded)leaves.push([id,'checkTree old fresh '+id]);return id;}
 const lower=treeDefs(t.l,prefix,path+'L',depth-1,graded),upper=treeDefs(t.r,prefix,path+'R',depth-1,graded);
 source+='def '+id+'Key : Word := '+fmt(t.key)+'\ndef '+id+'Tips : List Tip := '+fmt(t.tips)+'\ndef '+id+' : Tree := .node '+id+'Key '+id+'Tips '+lower+' '+upper+'\n';if(graded){leaves.push([id+'At','checkTips old fresh '+id+'Key '+id+'Tips']);spines.push(id);}return id;}
 const treeA=treeDefs(old.tree,'base','',old.groups>80?4:old.groups>15?2:0,true),treeB=treeDefs(fresh.tree,'next','',fresh.groups>80?3:0,false);
 source+='def old : Tree := '+treeA+'\ndef fresh : Tree := '+treeB+'\nend '+ns+'\n';files.push([family+'Tables',source]);let page=0,names=[],lemmas=[];
 for(let i=0;i<leaves.length;i+=4){const name=family+'Audit'+String(++page).padStart(2,'0');let pageSource='module\nprelude\npublic import '+family+'Tables\npublic section\nnamespace '+ns+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n';const defs=[];for(const [id,goal] of leaves.slice(i,i+4)){const tk='grade'+id;defs.push(tk);lemmas.push(tk);pageSource+='theorem '+tk+' : '+goal+' = true := by decide +kernel\n';}pageSource+='end '+ns+'\n'+defs.map(x=>'#print axioms '+ns+'.'+x).join('\n')+'\n';files.push([name,pageSource]);names.push(name);}
 let assembly='module\nprelude\n'+names.map(n=>'public import '+n).join('\n')+'\npublic section\nnamespace '+ns+'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ntheorem full : checkTree old fresh old = true := by\n  change checkTree old fresh '+treeA+' = true\n';
 if(!spines.length)assembly+='  exact '+lemmas[0]+'\n';else assembly+='  simp only ['+[...spines,'checkTree',...lemmas,'Bool.true_and'].join(',')+']\n';
 assembly+='theorem all_extensions (a b : Tip) (other : Word) (ordered : b.1 < a.1)\n    (h : ∀ i < (a::b::other).length, member old (drop i (a::b::other)) = true) :\n    member fresh (a::b::other) = true := covers full a b other ordered h\nend '+ns+'\n#print axioms '+ns+'.full\n#print axioms '+ns+'.all_extensions\n';files.push([family+'Coverage',assembly]);
 families[family]={shape:tag,source:old.words.length,target:fresh.words.length,groups:old.groups,checks:leaves.length,order:[family+'Tables',...names,family+'Coverage']};
 }
 return {families,files};
}
const dir=path.dirname(fileURLToPath(import.meta.url)), out=process.argv[2], manifest=JSON.parse(readFileSync(path.join(dir,"frame-kernel.json"),"utf8"));
if (!out) throw Error("Usage: node emit_frame_kernel.mjs output_directory");
const input=readFileSync(path.join(dir,"evidence.json"));
const hash=s=>createHash("sha256").update(s).digest("hex");
if(hash(input)!==manifest.anchoredEvidence)throw Error("Source evidence SHA-256 differs");
mkdirSync(out,{recursive:true});
for(const [name,text] of genFrameKernel(JSON.parse(input)).files){
  if(hash(text)!==manifest.modules[name])throw Error("Generated Lean SHA-256 differs: "+name);
  writeFileSync(path.join(out,name+".lean"),text);
}
