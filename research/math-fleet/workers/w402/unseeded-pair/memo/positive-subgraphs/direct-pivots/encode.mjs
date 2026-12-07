export function buildDirectPivots(source,rows){
 const ops=Array.from(rows,r=>typeof r==='number'?r:r.p).filter(p=>p!==25),bytes=Array(Math.ceil(5*ops.length/8)).fill(0);let bit=0;for(const token of ops){if(!Number.isInteger(token)||token<0||token>22||token===21)throw Error('invalid pivot');for(let k=0;k<5;k++,bit++)if(token&(1<<k))bytes[bit>>>3]|=1<<(bit%8);}
 function wordTable(b){const words=[];for(let p=0;p<b.length;p+=1024){let hex='';for(const v of b.slice(p,p+1024).reverse())hex+=v.toString(16).padStart(2,'0');words.push('0x'+(hex.replace(/^0+/,'')||'0'));}function bank(lo,hi,indent){if(hi-lo===1)return indent+words[lo];const k=(lo+hi)>>>1;return indent+'if index < '+k+' then\n'+bank(lo,k,indent+'  ')+'\n'+indent+'else\n'+bank(k,hi,indent+'  ');}return 'noncomputable def pivotWord (index : Nat) : Nat :=\n  if index < '+words.length+' then\n'+bank(0,words.length,'    ')+'\n  else 0\n\n';}
 const start=source.indexOf('namespace W402.OrientedMemo'),finish=source.indexOf('end W402.OrientedMemo',start)+'end W402.OrientedMemo'.length;
 if(start<0||finish<start)throw Error('oriented module missing');
 let helper=source.slice(start,finish).replaceAll('W402.OrientedMemo','W402.HintedMemo').replace('highPair_impossible deficient branch splitAt','highPair_impossible splitAt');
 const before=helper.indexOf('def orientedDecode'),def=`def hintedBranch (word : Nat → Nat) (board : Board) (cursor : Cursor) (long : Bool) :
    Option (Action Board (Nat → Nat) × Nat) :=
  let token := pivotRank word cursor.pivotBit 32
  let after := ({cursor with pivotBit := token.2} : Cursor).encode
  if token.1 = 22 then
    if highPair board then some (.split [], after) else none
  else splitAt board token.1 after long

`;
 helper=helper.slice(0,before)+def+helper.slice(before).replace(/\bbranch\b/g,'hintedBranch');
 const bs=helper.indexOf('private theorem branch_shape'),be=helper.indexOf('private theorem decode_split',bs),head=helper.slice(bs,helper.indexOf(' := by',bs)+6);
 const proof=`
  let token := pivotRank word cursor.pivotBit 32
  let next := ({cursor with pivotBit := token.2} : Cursor).encode
  change (if token.1 = 22 then
      (if highPair board then some (.split [], next) else none)
    else splitAt board token.1 next long) = some (.split children, after) at checked
  by_cases tag : token.1 = 22
  · rw [if_pos tag] at checked
    by_cases high : highPair board = true
    · rw [if_pos high] at checked
      have equal := Action.split.inj (congrArg Prod.fst (Option.some.inj checked))
      exact Or.inl ⟨high, equal.symm⟩
    · rw [if_neg high] at checked
      cases checked
  · rw [if_neg tag] at checked
    exact Or.inr ⟨token.1, splitAt_shape checked⟩

`;if(!head.includes('hintedBranch word board cursor long')||!head.endsWith(':= by'))throw Error('unexpected branch lemma');helper=helper.slice(0,bs)+head+proof+helper.slice(be);
 let body=(source.slice(0,start)+helper+source.slice(finish)).replaceAll('W402.OrientedMemo.','W402.HintedMemo.');const p=body.indexOf('noncomputable def pivotWord '),q=body.indexOf('noncomputable def referenceWord ',p);body=body.slice(0,p)+wordTable(bytes)+body.slice(q);body=body.replace(/def pivotBytes : Nat := [0-9]+/,'def pivotBytes : Nat := '+bytes.length);
 const m=body.match(/fullProgram.check (\d+) initialBoard (\d+) (\d+) = true/);if(!m)throw Error('root check missing');const old=BigInt(m[3]),newOffset=(old>>20n<<20n)+BigInt(bit);body=body.replaceAll(m[3],newOffset.toString());
 return {source:body,helper,metadata:{nodes:rows.length,ordinary:ops.length,positiveCopies:rows.length-ops.length,highChecks:ops.filter(x=>x===22).length,directPivots:ops.filter(x=>x<22).length,bits:bit,pivotBytes:bytes.length,finalCursor:newOffset.toString()}};
}
