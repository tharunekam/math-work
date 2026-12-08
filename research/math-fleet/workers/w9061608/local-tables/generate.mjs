import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||![3,13,14,15].includes(order))throw Error('usage: node generate.mjs W402_DIRECT_DIR 3|13|14|15 OUT_LEAN');
const base=pathToFileURL(resolve(dir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
function localData(order,source,verifyDirect,unpackWire,expandBank,fromBase64) {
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
 return {nodes,postorder:visits};
}
function packLocal(order,dag){
 const {nodes,postorder}=dag,position=new Map(postorder.map((j,i)=>[j,i]));
 if(position.size!==nodes.length||postorder.at(-1)!==0)throw Error("incomplete postorder");
 const base=BigInt(nodes[0].edges), width=Math.max(1,Math.ceil(Math.log2(nodes.length))),digits=BigInt(width), mask=(1n<<digits)-1n, words=[],wordIds=new Map,boards=[],moves=[];
 const indexWord=w=>{let key=w.toString(16);if(!wordIds.has(key)){wordIds.set(key,words.length);words.push(w)}return wordIds.get(key)};
 const asWord=xs=>xs.reduceRight((v,x)=>(v<<5n)+BigInt(x),0n);
 const movesUncoded=[];
 for(const [i,j] of postorder.entries()){
   const b=nodes[j], edges=BigInt(b.edges);
   if(b.size!==order||((edges&base)!==base))throw Error("board differs from the rooted path");
   let chords=0n, restored=base;
   for(let v=order-1;v>=0;v--)for(let u=v-2;u>=0;u--){const a=1n<<BigInt(22*u+v),back=1n<<BigInt(22*v+u); if(!(a&edges))continue; chords=(chords<<10n)+BigInt(u+32*v);restored|=a|back}
   const marks=Array.from({length:order},(_,i)=>i).filter(v=>(b.marks>>v)&1);
   if(restored!==edges||marks.length>2)throw Error("board encoding");
   const marked=marks.reduceRight((x,v)=>(x<<5)+v+1,0);
   boards.push((chords<<10n)+BigInt(marked));
   if(b.prior!==undefined){
     const prev=position.get(b.prior);if(!(prev<i))throw Error("forward copy");
     movesUncoded.push({copy:true,prev,word:indexWord(BigInt(b.word))});
   }else{
     if(b.paths.length!==1||b.paths[0].length!==order)throw Error("one Hamilton path required");
     let last=i;const gaps=[];for(const child of b.children.toReversed()){const next=position.get(child);if(!(next<last))throw Error("forward child");gaps.push(last-next);last=next}
     const packed=gaps.reduceRight((v,x)=>(v<<digits)+BigInt(x),0n);
     movesUncoded.push({copy:false,pivot:b.pivot,word:indexWord(asWord(b.paths[0])),gaps:packed});
   }
 }
 const wd=Math.max(1,Math.ceil(Math.log2(words.length))),wordBits=BigInt(wd),wm=(1n<<wordBits)-1n;
 for(const op of movesUncoded){
   const payload=op.copy?BigInt(op.prev)+(BigInt(op.word)<<digits):BigInt(op.pivot)+(BigInt(op.word)<<5n)+(op.gaps<<(5n+wordBits));
   moves.push(2n*payload+BigInt(op.copy));
 }
 let copies=0,pivots=0,chordsChecked=0,childReferences=0;
 for(const [i,id] of postorder.entries()){
   const b=nodes[id],bc=boards[i],op=moves[i],data=op>>1n;let e=base,m=0,md=Number(bc&1023n),cs=bc>>10n;
   for(;md;md>>=5){const label=(md&31)-1;if(label<0)throw Error("empty intermediate mark");m|=1<<label}
   for(;cs;cs>>=10n){const u=Number(cs&31n),v=Number((cs>>5n)&31n);e|=(1n<<BigInt(22*u+v))|(1n<<BigInt(22*v+u));chordsChecked++}
   if(b.marks!==m||e!==BigInt(b.edges))throw Error("row reconstruction");
   if(op&1n){copies++;const im=words[Number(data>>digits)],target=postorder[Number(data&mask)];if(target!==b.prior||im!==BigInt(b.word))throw Error("copy mismatch")}
   else {
     pivots++;const u=Number(data&31n),path=words[Number((data>>5n)&wm)],xs=Array.from({length:order},(_,k)=>Number((path>>BigInt(5*k))&31n));
     const kids=[];let limit=i;
     for(let g=data>>(5n+wordBits);g;g>>=digits){const d=Number(g&mask);if(!d||d>limit)throw Error("gap");limit-=d;kids.unshift(postorder[limit])}
     if(u!==b.pivot||JSON.stringify(xs)!==JSON.stringify(b.paths[0])||JSON.stringify(kids)!==JSON.stringify(b.children))throw Error("pivot mismatch");childReferences+=kids.length;
   }
 }
 const hex=a=>a.map(w=>"0x"+w.toString(16));
 return {order,base:"0x"+base.toString(16),width,wordBits:wd,boards:hex(boards),moves:hex(moves),words:hex(words),audit:{nodes:nodes.length,copies,pivots,chordsChecked,childReferences,sharedWords:words.length,rawLiteralBytes:[...hex(boards),...hex(moves),...hex(words)].reduce((n,s)=>n+s.length,0)}};
}
function emitLocalTable(p,blockSize=24){
 const n=p.order,count=p.boards.length,namespace="W402.LongestPath.Fixed.LocalCertificate.Table.T"+String(n).padStart(2,"0"),lines=["import LocalTable","",`namespace ${namespace}`,"open W402.LongestPath.Fixed.LocalCertificate","open W402.LongestPath.Fixed.LocalCertificate.Table",""];
 function lookup(key,values){
  let serial=0;
  function tree(a,b){
   const name=key+(serial++);
   if(b-a<=48){lines.push(`private def ${name} (i : Nat) : Nat := [${values.slice(a,b).join(",")}].getD (i-${a}) 0`);return name}
   const m=a+Math.floor((b-a)/2),left=tree(a,m),right=tree(m,b);
   lines.push(`private def ${name} (i : Nat) : Nat := if i < ${m} then ${left} i else ${right} i`);return name
  }
  return tree(0,values.length);
 }
 const b=lookup("b",p.boards),op=lookup("m",p.moves),words=lookup("w",p.words);
 lines.push(`private def board (i : Nat) := decodeBoard ${n} ${p.base} (${b} i)`,
   `private def move (i : Nat) := decodeMove ${n} ${p.width} ${p.wordBits} ${words} i (${op} i)`,
   `private def ok (i : Nat) := checkRow ${n} board i (move i)`,"");
 const spans=[];
 for(let start=0;start<count;start+=blockSize){
   let len=Math.min(blockSize,count-start),nm="s"+start;
   lines.push("set_option maxRecDepth 10000 in",`private theorem ${nm} : Span ok ${start} ${start+len} := chunk_sound ok ${start} ${len} (by decide +kernel)`);
   spans.push(nm);
 }
 function merge(a,b){if(b===a+1)return spans[a];const m=(a+b)>>1;return `(join ${merge(a,m)} ${merge(m,b)})`}
 lines.push(`private theorem checked : Span ok 0 ${count} :=`, `  ${merge(0,spans.length)}`,"",
   `theorem root_excluded : Excluded ${n} (PackedBoard.pack (pathDiagram ${n})) := by`,
   `  have root : PackedBoard.pack (pathDiagram ${n}) = board ${count-1} := by rfl`,
   "  rw [root]",`  exact table_sound ${n} ${count} board move (fun i h => checked i (Nat.zero_le _) h) ${count-1} (by decide)`,"",`end ${namespace}`,"");
 return lines.join("\n");
}
const data=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
const dag=localData(order,data,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'));
const entry=packLocal(order,dag),source=emitLocalTable(entry);
const sha256=createHash('sha256').update(source).digest('hex');
const expected={"3":"99e30db459f3a5faf50d91450ea685bd7850ace7f8ca9a4a1bc5568f9d67cf9a","13":"ed5e67e6534455902a09838c70f6f523a6a470749af82b185ac80d021454e0ca","14":"132dacb5cd217ebd9fcd61a02d78062df5b736bbda95e86b64a2e091ba9934f5","15":"5b4aa28f12d4178fc4ca74a787947c5d775b93e6721c1d8b875a0240e9ac84fb"};
if(sha256!==expected[order])throw Error('topological table hash');
writeFileSync(output,source);
console.log(JSON.stringify({...entry.audit,bytes:Buffer.byteLength(source),sha256}));
