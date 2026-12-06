"use strict";
function explicitOuter(src){
 const b=src.indexOf('namespace MathFleet.W114.ZeroThree.Branch61Compact'),e=src.indexOf('end MathFleet.W114.ZeroThree.Branch61Compact',b);
 let s=src.slice(b,e),a=s.indexOf('private def packetCut'),t=s.indexOf('private def p0',a);
 if([b,e,a,t].some(v=>v<0))throw Error('Missing prime61 cohort');
 const helper=`private structure Fact (s : State) : Prop where
  proof : StateValid s

private abbrev V (code : ℕ) := Fact (unpackState code)

private def A {s : State} (h : Fact s) : Accepted := ⟨s,h.proof⟩

private theorem C {s : State} (cursor : ℕ) (cuts : List Accepted)
    (ok : (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Fact s :=
  ⟨verifyPolicyChunk s cuts rowPolicy 0 cursor ok⟩

`;
 let count=0;s=s.slice(0,a)+helper+s.slice(t).replace(/^private def (\w+) := (cut|packetCut) (0x[\da-f]+|\([^\n]+\)) (0x[\da-f]+|0) \[([a-z\d,]*)\]$/gm,(_,id,kind,state,cursor,depend)=>{
   count++;const ds=depend?depend.split(',').map(v=>'A '+v).join(','):'';
   return 'private lemma '+id+' : '+(kind==='cut'?'V':'Fact')+' '+state+' := C '+cursor+' ['+ds+']';
 });
 if(count!==171||s.includes('private def packetCut'))throw Error('Could not classify all 171 independent outer checks');
 let result=src.slice(0,b)+s+src.slice(e);
 const x=result.indexOf('structure Book where'),y=result.indexOf('inductive Bytes where',x);if(x<0||y<0)throw Error('Missing original packet schema');
 result=result.slice(0,x)+result.slice(y);
 result=result.replace('structure Packet where\n  cut : Bytes\n  sparse : Bytes\n  sparseBytes : ℕ\n  tagBook : Book','structure Packet where\n  sparse : Bytes\n  sparseBytes : ℕ').replace('structure Position where\n  bit : ℕ\n  byte : ℕ','structure Position where\n  byte : ℕ').replace('⟨p.bit,k,p.index+1,next⟩','⟨k,p.index+1,next⟩').replace('⟨0,offset,index,if next=0 then endIndex else index+next-1⟩','⟨offset,index,if next=0 then endIndex else index+next-1⟩');
 const u=result.indexOf('def firstPage : Packet :='),v=result.indexOf('end MathFleet.W114.Branch47Data',u),chunk=result.slice(u,v);
 const head=chunk.match(/def firstPage : Packet :=\n  ⟨\.word 0,\n   \.word (0x[\da-f]+),/),body=chunk.match(/def packet : Packet :=\n  ⟨\.word 0,\n   (\(B [^\n]+),firstPage\.sparseBytes,firstPage\.tagBook⟩/);
 if(!head||!body)throw Error('Stale sparse packet layout');
 result=result.slice(0,u)+'private def firstPage : Bytes := .word '+head[1]+'\n\ndef packet : Packet :=\n  ⟨'+body[1].replace('firstPage.sparse','firstPage')+',46351⟩\n\n'+result.slice(v);
 if(/\bBook\b|firstPage\.sparse|\.tagBook|p\.bit|structure Position where\n  bit/.test(result))throw Error('The obsolete bit cursor survives');
 return result;
}
function verifyOuter(old,nov,expectedBytes) {
 const oldReg=old.slice(old.indexOf('namespace MathFleet.W114.ZeroThree.Branch61Compact'),old.indexOf('end MathFleet.W114.ZeroThree.Branch61Compact'));
 const newReg=nov.slice(nov.indexOf('namespace MathFleet.W114.ZeroThree.Branch61Compact'),nov.indexOf('end MathFleet.W114.ZeroThree.Branch61Compact'));
 const r=[...oldReg.matchAll(/^private def (\w+) := (cut|packetCut) (0x[\da-f]+|\([^\n]+\)) (0x[\da-f]+|0) \[([a-z\d,]*)\]$/gm)];
 const c=[...newReg.matchAll(/^private lemma (\w+) : (V|Fact) (0x[\da-f]+|\([^\n]+\)) := C (0x[\da-f]+|0) \[((?:A [A-Za-z\d]+(?:,A [A-Za-z\d]+)*)?)\]$/gm)];
 if(r.length!==171||c.length!==171)throw Error('Incomplete outer frontier');
 const declared=new Set();let edges=0,packed=0,native=0;
 for(let i=0;i<171;i++){const a=r[i],b=c[i],deps=b[5]?b[5].split(',').map(q=>q.slice(2)):[];
  if(a[1]!==b[1]||(a[2]==='cut'?'V':'Fact')!==b[2]||a[3]!==b[3]||a[4]!==b[4]||a[5]!==deps.join(',')||deps.some(j=>!declared.has(j)))throw Error('Dropped or changed original subtree '+i);
  declared.add(b[1]);edges+=deps.length;if(b[2]==='V')packed++;else native++;
 }
 const begin=nov.indexOf('namespace MathFleet.W114.Branch47Data'),end=nov.indexOf('end MathFleet.W114.Branch47Data',begin),p=nov.slice(begin,end),first=p.match(/firstPage : Bytes := \.word (0x[\da-f]+)/)[1];
 const root=p.slice(p.indexOf('def packet : Packet :=')).match(/⟨(\(B .*\)),46351⟩/)[1];
 const tokens=root.match(/\(|\)|B|W|firstPage|0x[\da-f]+|\d+/g);let k=0;
 function decode(){const t=tokens[k++];if(t==='firstPage')return [BigInt(first)];if(t!=='(')throw Error('Malformed packet');
  const kind=tokens[k++];let out;if(kind==='W')out=[BigInt(tokens[k++])];else if(kind==='B'){
    const ev=decode(),od=decode();if(ev.length<od.length||ev.length>1+od.length)throw Error('Invalid block interleave');out=[];for(let j=0;j<ev.length;j++){out.push(ev[j]);if(j<od.length)out.push(od[j]);}
  }else throw Error('Invalid packet tag');if(tokens[k++]!==')')throw Error('Unbalanced packet');return out;
 }
 const words=decode();if(k!==tokens.length)throw Error('Unexpected packet tokens');
 for(let j=0;j<46351;j++){const b=Number((words[Math.floor(j/512)]>>BigInt(8*(j%512)))&255n);if(b!==expectedBytes[j])throw Error('Sparse price data changed at '+j)}
 if(/\b(p\.bit|tagBook|firstPage\.sparse)\b/.test(nov)||!nov.includes('⟨offset,index,if next=0 then endIndex else index+next-1⟩'))throw Error('Inconsistent price cursor');
 return {outer_proof_declarations:c.length,packed_states:packed,direct_states:native,typed_links:edges,original_sparse_price_bytes:46351,price_words:words.length};
}
module.exports={explicitOuter,verifyOuter};
