export function assembleRanked(source,rankKernel,p) {
  function section(start,end,replacement){const a=source.indexOf(start),b=source.indexOf(end,a+start.length);if(a<0||b<=a||source.indexOf(start,a+start.length)>=0)throw Error('ambiguous source region '+start);source=source.slice(0,a)+replacement+source.slice(b);}
  const body=rankKernel.slice(rankKernel.indexOf('def chooseVertex '),rankKernel.indexOf('\nend W402.EndpointMasks'));
  const gate=`
def unpackRanks : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, words =>
    if words = 0 then [] else ((words &&& 255)-1) :: unpackRanks fuel (words >>> 8)

def pruneFifteen (guide : Nat) (rows : Nat → Nat) (start used targets : Nat) : Nat :=
  if guide = 0 then pruneRows rows 15 start used targets else
    pruneRanks rows 6 9 ⟨start, used⟩ (unpackRanks 5 (guide-1)) targets

theorem pruneFifteen_removed (guide : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneFifteen guide rows start used targets).testBit last = false) :
    (endpoints neighbors 15 start used).testBit last = true := by
  by_cases missing : guide = 0
  · rw [pruneFifteen, if_pos missing] at removed
    exact pruneRows_removed rows neighbors edge _ _ _ _ _ present removed
  · rw [pruneFifteen, if_neg missing] at removed
    exact pruneRanks_removed rows neighbors edge 6 9 last ⟨start, used⟩ _ _ present removed

`;
  section('def pruneChosen ','def pruneRowCycles ',body+'\n'+gate);
  function huffman(name,alph){
    function tree(lo,hi,ind){
      if(lo===hi){const a=alph.levels[lo];return `(${a.width}, ${a.start} + ((v >>> ${alph.maxWidth-a.width}) - ${a.first}))`;}
      const mid=(lo+hi)>>>1;
      return `if v < ${alph.levels[mid].end} then\n${ind}  ${tree(lo,mid,ind+'  ')}\n${ind}else\n${ind}  ${tree(mid+1,hi,ind+'  ')}`;
    }
    return `def ${name} (v : Nat) : Nat × Nat :=\n  ${tree(0,alph.levels.length-1,'  ')}\n\n`;
  }
  if(p.tag.maxWidth>17||p.rank.maxWidth>17||p.rank.valueBits>8||p.positionWidth!==20)throw Error('unsupported decoder');
  const read=(a,at)=>`((reverseWindow (bitsAt data.instructions ${at} 17)) >>> ${17-a.maxWidth})`;
  const rankRead=`def readRanks (data : Bytes) : Nat → Nat → Nat × Nat
  | 0, pos => (0, pos)
  | count+1, pos =>
    let slot := rankSlot ${read(p.rank,'pos')}
    let rank := bitsAt data.tags (${p.rank.bitBase}+${p.rank.valueBits}*slot.2) ${p.rank.valueBits}
    let tail := readRanks data count (pos+slot.1)
    (rank+1+(tail.1 <<< 8), tail.2)

`;
  section('def symbolSlot (v : Nat)','def wireNat (words',huffman('symbolSlot',p.tag)+huffman('rankSlot',p.rank)+rankRead);
  section('  let slot := symbolSlot (reverseWindow (bitsAt data.instructions raw 17))','  if tag = 22',
`  let slot := symbolSlot ${read(p.tag,'raw')}
  let symbol := bitsAt data.tags (${p.tag.valueBits}*slot.2) ${p.tag.valueBits}
  let tag := symbol &&& 63
  let atByte := raw+slot.1
`);
  const old='  return (.expand (tag%32) (decide (32≤tag)) (symbol >>> 6), atByte-base)';
  if(source.split(old).length!==2)throw Error('missing expansion');
  return source.replace(old,`  let count := symbol >>> 6
  if count = 0 then return (.expand (tag%32) (decide (32≤tag)) 0, atByte-base)
  let (words, stop) := readRanks data (count-1) atByte
  return (.expand (tag%32) (decide (32≤tag)) (words+1), stop-base)`);
}

export function installRankTables(src,bank) {
  for(const name of ['instructions','units','tags']){
    const data=bank[name],limbs=[];
    for(let offset=0;offset<data.length;offset+=1024){
      let n=0n;for(let j=Math.min(offset+1024,data.length)-1;j>=offset;j--)n=n*256n+BigInt(data[j]);
      limbs.push(n===0n?'0':'0x'+n.toString(16));
    }
    function tree(lo,hi,ind){
      if(hi-lo===1)return limbs[lo];
      const mid=Math.floor((lo+hi)/2);
      return `if i < ${mid} then\n${ind}  ${tree(lo,mid,ind+'  ')}\n${ind}else\n${ind}  ${tree(mid,hi,ind+'  ')}`;
    }
    const marker=`noncomputable def ${name} (i : Nat) : Nat :=\n`,start=src.indexOf(marker,src.indexOf('namespace W402.BlockNumbers\n')),end=src.indexOf('\n  else 0\n',start);
    if(start<0||end<start||src.indexOf(marker,start+1)>=0)throw Error('ambiguous numerical source '+name);
    src=src.slice(0,start)+marker+`  if i < ${limbs.length} then\n    ${tree(0,limbs.length,'    ')}`+src.slice(end);
  }
  return src;
}
