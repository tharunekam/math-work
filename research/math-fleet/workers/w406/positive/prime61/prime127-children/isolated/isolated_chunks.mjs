import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {renderCuts} from '../typed-cuts.mjs';

const dir=path.dirname(fileURLToPath(import.meta.url));
const old=fs.readFileSync(path.join(dir,'Original257.lean'),'utf8');
const blob=s=>createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0'+s).digest('hex');
if(blob(old)!=='a5fb63d175a5f481671d64f29d08222b4b64a612')throw Error('Wrong input');
const root=JSON.parse(fs.readFileSync(path.join(dir,'tree.json'),'utf8'));
const header=old.slice(0,old.indexOf('namespace Boundary4924Chunk00000\n'));
const tail=old.slice(old.indexOf('theorem Boundary4924 : Valid'));
const values=new Set();
let count=0,edges=0;
function walk(t){
 count++;edges+=t.children.length;
 for(const x of t.st.xs)values.add(x);
 const z=t.st.xs.reduce((a,b)=>a*BigInt(b),6n);
 const es=BigInt((33n*z/32n).toString(2).length-1);
 if(BigInt(t.st.D)!==(1n<<es)|| t.st.xs.reduce((a,b)=>BigInt(a)>BigInt(b)?a:b)!==t.st.b)
    throw Error('Failed support reconstruction');
 for(const t2 of t.children)walk(t2);
}
walk(root);
if(count!==8023||edges!==8022)throw Error('Missing tree nodes');
const options=[],original=renderCuts(root,count,64,'Boundary4924Chunk');
const prior=header+original.rendered+'\n\n'+tail;
if(prior!==old)throw Error('Original expanded tree differs by bytes');
function make(n){
 const {blocks}=renderCuts(root,count,n,'T');
 const dictionary=[...new Set(blocks.flatMap(b=>b.st.xs))].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
 const dict=new Map(dictionary.map((x,i)=>[x,i+1])),bits=BigInt(dictionary.length.toString(2).length);
 const width=1n<<bits,longest=Math.max(...blocks.map(b=>b.st.xs.length));
 function code(s){
   let packed=0n;
   for(const x of [...s.xs].reverse())packed=packed*width+BigInt(dict.get(x));
   const v=packed*64n+BigInt(s.level);let copy=v/64n;const seq=[];
   while(copy){seq.push(dictionary[Number(copy%width)-1]);copy/=width;}
   if(JSON.stringify(seq)!==JSON.stringify(s.xs)||Number(v%64n)!==s.level)throw Error('Cut state decode');
   return '0x'+v.toString(16);
 }
 const generic=`private def atoms : Array ℕ := #[${dictionary.join(',')}]
private def atomList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, w => if w=0 then [] else (atoms[w%${width}-1]?).getD 0 :: atomList f (w/${width})
private def boundary (code : ℕ) : State :=
  let xs := atomList ${longest} (code/64)
  (code%64,xs.foldl max 0,2^((198*xs.prod/32).log2),xs)
private abbrev Accepts (s : State) (cuts : List VerifiedCut) (tree : Cert) :=
  checkTree (cuts.map VerifiedCut.state) s.1 s.2.1 s.2.2.1 s.2.2.2 tree = true
private structure Checked (s : State) where
  cuts : List VerifiedCut
  tree : Cert
  passed : PLift (Accepts s cuts tree)
private def check (code : ℕ) (cuts : List VerifiedCut) (tree : Cert)
    (h : PLift (Accepts (boundary code) cuts tree) := by
      constructor
      set_option maxRecDepth 131072 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Checked (boundary code) :=
  ⟨cuts,tree,h⟩
private def cut {s : State} (q : Checked s) : VerifiedCut :=
  verifyCut s q.cuts q.tree q.passed.down
namespace Certificate
noncomputable section
`;
 const definitions=blocks.map((b,i)=>{
   const cert=b.tree.replace(/@(\d+)@/g,(_,s)=>{
      const j=b.cuts.indexOf(Number(s));if(j<0||Number(s)>=i)throw Error('Incorrect child cut');
      return '.cut '+j;
   }).replaceAll(',\n  ',',');
   return `def c${i} := check ${code(b.st)} [${b.cuts.map(j=>'cut c'+j).join(',')}] (${cert})`;
 }).join('\n');
 const txt=header+generic+definitions+'\nend\nend Certificate\n\n'+tail.replace('Boundary4924Chunk00166.checked.proof',`(cut Certificate.c${blocks.length-1}).proof`);
 return {txt,blocks:blocks.length,bound:n,max:Math.max(...blocks.map(b=>b.count)),dict:dictionary.length,longest,
         edges:blocks.reduce((a,b)=>a+b.cuts.length,0)};
}
let selected;
for (const n of [4,5,6,7,8,9,10,12,16,24,32]){
 const s=make(n),size=Buffer.byteLength(s.txt);
 options.push({bound:n,blocks:s.blocks,bytes:size});
 if(size<=524288){selected=s;break;}
}
if(!selected)throw Error('No candidate fits');
const {txt,...metadata}=selected;
fs.writeFileSync(path.join(dir,'Isolated257.lean'),txt);
const receipt={source:blob(old),blob:blob(txt),sha256:createHash('sha256').update(txt).digest('hex'),bytes:Buffer.byteLength(txt),replayed_original_bytes:true,
 original_bound:64,original_blocks:167,original_nodes:8023,original_edges:8022,original_stock_run:47710918683,original_stock_job:146276133130,
 original_verdict:'fault; checker produced no verdict (exit 143); systemd journal reported OOM at 6 GiB',options,...metadata};
fs.writeFileSync(path.join(dir,'isolated257.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(receipt);
