// Usage: node generate.js path/to/original/Rice.lean output-dir
function generate(source,blob){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const ranks=[];let oldPieces=0,oldBits=0;
 for(const m of source.matchAll(/\((\d+),(\d+),(0x[0-9a-f]+)\)/g)){
  oldPieces++;let n=+m[1],k=+m[2],w=BigInt(m[3]),base=0;
  for(let i=0;i<n;i++){assert(w!==0n,"truncated original");let q=0;while(!(w&1n)){w>>=1n;q++}w>>=1n;let rem=Number(w&((1n<<BigInt(k))-1n));w>>=BigInt(k);let v=base+q*2**k+rem;assert(v<8779,"old rank");ranks.push(v);base=v+1;oldBits+=q+1+k}assert(w===0n,"original tail");
 }
 assert(oldPieces===549&&ranks.length===52664&&new Set(ranks).size===8779&&oldBits===415921,"wrong corpus");
 const size=240, stages=[];for(let i=0;i<ranks.length;i+=size)stages.push(ranks.slice(i,i+size));
 const symbol=(v,base)=>v<base?14:Math.floor(Math.log2(v-base+1));
 const freq=Array(15).fill(0);
 for(const stage of stages){let base=0;for(let v of stage){freq[symbol(v,base)]++;base=v+1}}
 let heap=freq.map((n,b)=>({n,bs:[b]})),lens=Array(15).fill(0);
 while(heap.length>1){heap.sort((a,b)=>a.n-b.n||a.bs[0]-b.bs[0]);let a=heap.shift(),b=heap.shift();for(let k of [...a.bs,...b.bs])lens[k]++;heap.push({n:a.n+b.n,bs:[...a.bs,...b.bs]})}
 let code=0,prev=0;const codes=[];
 for(const b of lens.map((_,i)=>i).sort((a,b)=>lens[a]-lens[b]||a-b)){let l=lens[b];code<<=l-prev;let reversed=0;for(let i=0;i<l;i++)reversed=(reversed<<1)|((code>>i)&1);codes.push({b,l,c:reversed});code++;prev=l}
 const maxLen=Math.max(...lens);assert(maxLen===10,"prefix max length");
 const lut=Array.from({length:1<<maxLen},(_,w)=>{const m=codes.filter(x=>w%(1<<x.l)===x.c);assert(m.length===1,"nonexclusive prefix");return m[0]});
 const words=[];let bits=0,escapes=0,maxBits=0;for(const stage of stages){
  let base=0,word=0n,pos=0;
  for(const v of stage){const b=symbol(v,base),x=codes.find(x=>x.b===b);const payload=b===14?v:v-base+1-(1<<b);assert(payload>=0&&payload<(1<<b),"payload");word|=BigInt(x.c)<<BigInt(pos);pos+=x.l;word|=BigInt(payload)<<BigInt(pos);pos+=b;if(b===14)escapes++;base=v+1}
  // Independently decode using the full exhaustive prefix lookup, not the encoder's symbol logic.
  let check=word;let actual=[];base=0;let consumed=0;
  for(let i=0;i<stage.length;i++){const x=lut[Number(check&1023n)];check>>=BigInt(x.l);const value=Number(check&((1n<<BigInt(x.b))-1n));check>>=BigInt(x.b);let v=x.b===14?value:base+(1<<x.b)-1+value;assert(v>=0&&v<8779,"rank range");actual.push(v);base=v+1;consumed+=x.l+x.b}
  assert(check===0n&&consumed===pos&&actual.every((v,i)=>v===stage[i]),"stage mismatch");
  words.push([stage.length,word]);bits+=pos;maxBits=Math.max(maxBits,pos)
 }
 // The actual Lean dispatcher uses a three-bit prefix, with only one secondary branch.
 const rare=codes.filter(x=>x.l>3);const short=codes.filter(x=>x.l===3);assert(short.length===7&&rare.every(x=>(x.c&7)===7),"unexpected canonical tree");
 const rareExpr=rare.slice(0,-1).map(x=>`if word % ${1<<x.l} == ${x.c} then (${x.l},${x.b}) else\n    `).join("")+`(${rare.at(-1).l},${rare.at(-1).b})`;
 function dispatch(w){let a=short.find(x=>x.c===w%8);if(a)return a;return rare.slice(0,-1).find(x=>w%(1<<x.l)===x.c)||rare.at(-1)}
 for(let i=0;i<1024;i++)assert(dispatch(i).b===lut[i].b&&dispatch(i).l===lut[i].l,"Lean dispatcher mismatch");
 let data=[];for(let i=0;i<words.length;i+=16)data.push(`private def chunk${i/16} : Array (Nat × Nat) := #[${words.slice(i,i+16).map(([n,w])=>`(${n},0x${w.toString(16)})`).join(",")}]`);
 data.push(`def pages : Array (Array (Nat × Nat)) := #[${Array.from({length:Math.ceil(words.length/16)},(_,i)=>"chunk"+i).join(",")}]`);
 const lean=`import Common\nnamespace W40RiceTape\n\n/-- Canonical prefix code, LSB first. Symbol 14 is an absolute rank reset. -/\ndef header (word : Nat) : Nat × Nat :=\n  match word % 8 with\n${short.sort((a,b)=>a.c-b.c).map(x=>`  | ${x.c} => (${x.l},${x.b})`).join("\n")}\n  | _ => ${rareExpr}\n\ndef decode : Nat → Nat → Nat → List Nat\n  | 0,_,_ => []\n  | n+1,base,word =>\n    let (l,b) := header word\n    let tail := word >>> l\n    let payload := tail % (1 <<< b)\n    let v := if b == 14 then payload else base + (1 <<< b) - 1 + payload\n    v :: decode n (v+1) (tail >>> b)\n\n${data.join("\n")}\n\ndef piece (i : Nat) :=\n  let (n,w) := (((pages[i/16]?).getD #[])[i%16]?).getD (0,0)\n  decode n 0 w\n\ndef span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)\nend W40RiceTape\n`;
 const pilot="import Rice\nnamespace W40PrefixCheck\n"+[0,Math.floor(stages.length/2),stages.length-1].map(i=>`set_option maxRecDepth 20000 in\nexample : W40RiceTape.piece ${i} = [${stages[i].join(",")}] := by decide +kernel\n`).join("")+"end W40PrefixCheck\n";
 const report={input_git_blob:blob,original_pieces:oldPieces,original_bits:oldBits,original_source_bytes:[...source].reduce((n,c)=>n+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0),original_stages:260,visits:ranks.length,distinct_ranks:new Set(ranks).size,pieces:words.length,stages:stages.length,max_visits_per_stage:size,new_bits:bits,max_bits_per_stage:maxBits,source_bytes:[...lean].reduce((n,c)=>n+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0),escapes,frequencies:freq,prefix_codes:codes,exhaustive_prefix_inputs_checked:1024,stage_roundtrips:words.length,rank_comparisons:ranks.length,scope:"Exact original rank order preserved, including stage resets. Numeric codec verification only; Lean pilot and official proof not run."};
 return {"Rice.lean":lean,"RiceCheck.lean":pilot,"groups.json":JSON.stringify(stages.map((_,i)=>[i,1]))+"\n","encoding.json":JSON.stringify(report,null,2)+"\n"};
}
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');const src=fs.readFileSync(process.argv[2]);const hash=crypto.createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex');if(hash!=="881a0b5cba1065c6531f69a24704521486d320a3")throw Error('input blob mismatch');const out=process.argv[3];fs.mkdirSync(out,{recursive:true});for(const [name,contents] of Object.entries(generate(src.toString('utf8'),hash)))fs.writeFileSync(path.join(out,name),contents);
