import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
const [dir,which,output]=process.argv.slice(2),order=Number(which);
if(!output||!(order>=3&&order<=21))throw Error('usage: node generate.mjs W402_DIRECT_DIR ORDER OUT_LEAN_OR_AUDIT');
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
function parentRecords(n,dag){
 const {nodes,postorder}=dag,pos=Array(nodes.length);for(let i=0;i<nodes.length;i++)pos[postorder[i]]=i;
 const parents=Array(nodes.length).fill(0),pivots=nodes.map(x=>x.pivot??-1),depths=Array(nodes.length).fill(0),sub=Array(nodes.length).fill(1);
 const edits={mark:0,edge:0,fresh:0};let deepest=0;
 for(const b of nodes){
  for(const j of b.children){
   const ch=nodes[j],p=b.pivot,i=pos[j],parent=pos[b.id],delta=parent-i;
   if(delta<=0||p===undefined)throw Error("bad parent");
   const diff=BigInt(ch.edges)^BigInt(b.edges);let label;
   if(diff===0n){label=0;if(ch.marks!==(b.marks|(1<<p))||ch.size!==b.size||ch.marks===b.marks)throw Error("bad mark");edits.mark++}
   else{const row=(diff>>BigInt(22*p))&((1n<<22n)-1n);if(row===0n||((row-1n)&row)!==0n)throw Error("nonunique edit");const v=row.toString(2).length-1;if(diff!==((1n<<BigInt(22*p+v))|(1n<<BigInt(22*v+p)))||ch.marks!==b.marks||ch.size!==Math.max(b.size,v+1))throw Error("bad edge");label=v+1;edits[v===b.size?"fresh":"edge"]++}
   parents[i]=32*delta+label;depths[j]=1+depths[b.id];deepest=Math.max(deepest,depths[j]);
  }
 }
 const recBoards=[];
 function recover(i,fuel){if(fuel<=0||parents[i]===0)return {size:n,edges:BigInt(nodes[0].edges),marks:0};const q=parents[i],j=i+(q>>5),u=pivots[postorder[j]],code=q&31,b=recover(j,fuel-1);if(!code)return {...b,marks:b.marks|(1<<u)};const v=code-1;return {...b,size:Math.max(b.size,v+1),edges:b.edges|(1n<<BigInt(22*u+v))|(1n<<BigInt(22*v+u))}}
 let childCount=0;for(const [i,id] of postorder.entries()){const b=nodes[id],x=recover(i,deepest);if(x.edges!==BigInt(b.edges)||x.marks!==b.marks||x.size!==b.size)throw Error("recovery mismatch");sub[i]=1+b.children.reduce((a,j)=>a+sub[pos[j]],0);const kids=[];for(let size=sub[i]-1,c=i-1;size>0;){kids.unshift(postorder[c]);size-=sub[c];c-=sub[c]}if(JSON.stringify(kids)!==JSON.stringify(b.children))throw Error("subtree edge mismatch");childCount+=kids.length}
 return {parents,sub,deepest,edits,childCount};
}
function joinParentArchive(n,dag,recordParent){
 const {nodes,postorder}=dag,N=nodes.length;const rank=Array(N);postorder.forEach((j,i)=>rank[j]=i);
 const raw=recordParent(n,dag),keys=new Map,words=[],intern=x=>{const key=x.toString(16);if(!keys.has(key)){keys.set(key,words.length);words.push(x)}return keys.get(key)};
 const co=ls=>ls.reduceRight((v,x)=>(v<<5n)|BigInt(x),0n);
 const loose=postorder.map((id,i)=>{const b=nodes[id];return b.prior===undefined?{u:b.pivot,paths:b.paths.map(p=>{if(p.length!==n)throw Error("front size");return intern(co(p))})}:{delta:i-rank[b.prior],w:intern(BigInt(b.word))}});
 const wb=Math.max(1,Math.ceil(Math.log2(words.length+1))),wd=BigInt(wb),wm=(1n<<wd)-1n;
 const ops=loose.map(o=>o.u===undefined?(2n*((BigInt(o.delta)<<wd)|BigInt(o.w))+1n):(2n*(BigInt(o.u)|(o.paths.reduceRight((a,i)=>(a<<wd)|BigInt(1+i),0n)<<5n))));
 let ordinary=0,empty=0,multiple=0;
 for(let i=0;i<N;i++){
   const b=nodes[postorder[i]],op=ops[i],v=op>>1n;
   if(op&1n){if(postorder[i-Number(v>>wd)]!==b.prior||words[Number(v&wm)]!==BigInt(b.word))throw Error("copy decode")}
   else{const paths=[];for(let code=v>>5n;code;code>>=wd){const word=words[Number(code&wm)-1];paths.push(Array.from({length:n},(_,k)=>Number((word>>BigInt(5*k))&31n)))}if(Number(v&31n)!==b.pivot||JSON.stringify(paths)!==JSON.stringify(b.paths))throw Error("witness list decode");if(paths.length===1)ordinary++;else if(paths.length===0)empty++;else multiple++}
 }
 const hex=n=>"0x"+n.toString(16);
 return {order:n,base:nodes[0].edges,maxDepth:raw.deepest,wb,parents:raw.parents.map(hex),sizes:raw.sub.map(hex),ops:ops.map(hex),words:words.map(hex),audit:{nodes:N,edgeRefs:raw.childCount,...raw.edits,copies:N-ordinary-empty-multiple,ordinary,empty,multiple,wordCount:words.length}};
}
function compressCoordinates(raw){
 const word=BigInt(raw),ls=[];for(let v=word;v;v>>=5n)ls.push(Number(v&31n));let prev=0,up=true;const tokens=[];
 for(const v of ls){let token,width;const next=up?prev+1:Math.max(0,prev-1),opposite=up?Math.max(0,prev-1):prev+1;
  if(v===next){token=0;width=1}else if(v===opposite){token=1;width=2;up=!up}else{token=3+4*v;width=7}tokens.push([token,width]);prev=v}
 let code=1n;for(const [token,width] of tokens.toReversed())code=(code<<BigInt(width))+BigInt(token);
 return code.toString(2).length<word.toString(2).length?2n*code+1n:2n*word;
}
function expandCoordinates(x){
 const key=BigInt(x);if((key&1n)===0n)return key>>1n;let code=key>>1n,word=0n,prev=0,up=true,count=0;
 while(code>1n){let v;if((code&1n)===0n){v=up?prev+1:Math.max(0,prev-1);code>>=1n}
 else if((code&3n)===1n){up=!up;v=up?prev+1:Math.max(0,prev-1);code>>=2n}
 else{v=Number((code>>2n)&31n);code>>=7n}
 if(count>=21)throw Error("coordinate bound");word|=BigInt(v)<<BigInt(5*count++);prev=v}
 return word;
}
function sortWords(p,compact,expand){
 const pairs=p.words.map((s,i)=>[compact(s),i]).sort(([a],[b])=>a<b?-1:a>b?1:0),to=Array(pairs.length),words=pairs.map(([w,i],j)=>{to[i]=j;if(expand(w)!==BigInt(p.words[i]))throw Error("moved witness");return "0x"+w.toString(16)});
 const wd=BigInt(p.wb),mask=(1n<<wd)-1n;
 const ops=p.ops.map(s=>{const op=BigInt(s),v=op>>1n;if(op&1n)return "0x"+(2n*((v&~mask)|BigInt(to[Number(v&mask)]))+1n).toString(16);
  const xs=[];for(let ids=v>>5n;ids;ids>>=wd)xs.push(to[Number(ids&mask)-1]+1);
  const next=xs.reduceRight((z,x)=>(z<<wd)|BigInt(x),0n);
  return "0x"+(2n*((next<<5n)|(v&31n))).toString(16)
 });
 const old=p.ops.map(BigInt);
 for(let i=0;i<ops.length;i++){const b=BigInt(ops[i])>>1n,o=old[i]>>1n;
  if(old[i]&1n){if(o>>wd!==b>>wd||expand(words[Number(b&mask)])!==BigInt(p.words[Number(o&mask)]))throw Error("copy reconstruction")}
  else{if((o&31n)!==(b&31n))throw Error("pivot vertex");let a=o>>5n,j=b>>5n;while(a||j){if(!j||!a||expand(words[Number(j&mask)-1])!==BigInt(p.words[Number(a&mask)-1]))throw Error("path reconstruction");a>>=wd;j>>=wd}}
 }
 return {...p,words,ops};
}
function pagesOf(xs,chunk){
 const a=xs.map(BigInt),pages=[];
 for(let start=0;start<a.length;start+=chunk){const part=a.slice(start,start+chunk);const width=Math.max(1,...part.map(v=>v.toString(2).length));if(width>127)throw Error("width");let packed=part.reduceRight((v,x)=>(v<<BigInt(width))|x,0n);const code=(packed<<7n)|BigInt(width);
  for(let j=0;j<part.length;j++){const w=code&127n,a=(code>>(7n+w*BigInt(j)))% (1n<<w);if(a!==part[j])throw Error("page decode")}pages.push("0x"+code.toString(16))}
 return pages;
}
function emitParentTable(p,pagesOf,blockSize=48){
 const n=p.order,N=p.ops.length,suff=String(n).padStart(2,"0"),ns="W402.LongestPath.Fixed.LocalCertificate.ParentTable.T"+suff,lines=["import ParentTable","",`namespace ${ns}`,"open W402.LongestPath.Fixed.LocalCertificate","open W402.LongestPath.Fixed.LocalCertificate.ParentTable",""];
 function lookup(short,xs){
  const pages=pagesOf(xs,64);
  function node(a,b){if(b-a===1)return pages[a];const m=(a+b)>>1;return `(if i<${m} then ${node(a,m)} else ${node(m,b)})`}
  function tree(a,b){const name=short+"p"+a+"_"+b;
    if(b-a<=12){lines.push(`private def ${name} (${b-a===1?"_i":"i"} : Nat) : Nat := ${node(a,b)}`);return name}
    const m=(a+b)>>1,left=tree(a,m),right=tree(m,b);lines.push(`private def ${name} (i : Nat) : Nat := if i<${m} then ${left} i else ${right} i`);return name}
  let root=tree(0,pages.length);lines.push(`private def ${short} (i : Nat) : Nat := pageRead ${root} i`);return short;
 }
 lookup("parent",p.parents);lookup("size",p.sizes);lookup("operation",p.ops);lookup("raw",p.words);
 lines.push(`private def board := recover ⟨${n},${p.base},0⟩ parent operation ${p.maxDepth}`,
  "private def word (i : Nat) := expandWord (raw i)",`private def move (i : Nat) := readMove ${n} ${p.wb} word size i (operation i)`,
  `private def ok (i : Nat) := checkRow ${n} board i (move i)`,"");
 const spans=[];
 for(let a=0;a<N;a+=blockSize){const b=Math.min(N,a+blockSize),nm="s"+a;lines.push("set_option maxRecDepth 10000 in",`private theorem ${nm} : Span ok ${a} ${b} := chunk_sound ok ${a} ${b-a} (by decide +kernel)`);spans.push(nm)}
 function join(a,b){if(b===a+1)return spans[a];let m=(a+b)>>1;return `(join ${join(a,m)} ${join(m,b)})`}
 lines.push(`private theorem checked : Span ok 0 ${N} :=`, `  ${join(0,spans.length)}`,"",
   `theorem root_excluded : Excluded ${n} (PackedBoard.pack (pathDiagram ${n})) := by`,
   `  have root : PackedBoard.pack (pathDiagram ${n}) = board ${N-1} := by rfl`,
   "  rw [root]",`  exact table_sound ${n} ${N} board move (fun i h => checked i (Nat.zero_le _) h) ${N-1} (by decide)`,"",`end ${ns}`,"");return lines.join("\n")
}
const data=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
const dag=localData(order,data,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'));
const archive=sortWords(joinParentArchive(order,dag,parentRecords),compressCoordinates,expandCoordinates);
const source=emitParentTable(archive,pagesOf);
const sha256=createHash('sha256').update(source).digest('hex');
const expected={"3":"37594b161a832dc489a62154bc9e5283f81a27c68932e009fc69f49f68e01c5c","13":"deeb61621c7122b0788c33b4880019cccbe231e56a151dcf928d3a8bfe8644cc","14":"85cd1489b2d71ffa386e8a3f6ece2aaccc8c116bfcf6976c45046385bf295ddf","15":"b3e181b1526565f3d14ea68320a40d664d369c44952f492bb20a659cc07f4283","16":"2a7c42c39c66eea35e341ceb7389d0fe9254747c03d86917c441dd2f5169d0ff","17":"4e5d0eff095a59a3409948ca7508e43c0202a0db1af3f3ce5f52df7403dc685c"};
if(expected[order]&&sha256!==expected[order])throw Error('parent graph proof hash');
if(output!=='audit')writeFileSync(output,source);
console.log(JSON.stringify({order,...archive.audit,max_edit_depth:archive.maxDepth,module_bytes:Buffer.byteLength(source),sha256}));
