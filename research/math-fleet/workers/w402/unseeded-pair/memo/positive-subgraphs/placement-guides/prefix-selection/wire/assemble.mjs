export function applyGuides(source,helper,p) {
  function once(a,b){const i=source.indexOf(a);if(i<0||i!==source.lastIndexOf(a))throw Error('Expected one '+a.slice(0,100));source=source.slice(0,i)+b+source.slice(i+a.length);}
  function all(a,b){if(!source.includes(a))throw Error(a);source=source.split(a).join(b);}
  once('def pruneRowCycles ',helper+'def pruneRowCycles ');
  all('pruneRowCycles (long : Bool) (rows','pruneRowCycles (long : Bool) (guide : Nat) (rows');
  all('pruneRowCycles_removed (long : Bool) (rows','pruneRowCycles_removed (long : Bool) (guide : Nat) (rows');
  once('if long then pruneRows rows 15 start used middle','if long then pruneFifteen guide rows start used middle');
  all('pruneRowCycles long rows','pruneRowCycles long guide rows');
  once('pruneRows_removed rows neighbors edge 15 start used middle last two removed','pruneFifteen_removed guide rows neighbors edge start used middle last two removed');
  all('pruneRowCycles long (namedRowBits board)','pruneRowCycles long guide (namedRowBits board)');
  once('pruneRowCycles long (pastRows board pivot past)','pruneRowCycles long 0 (pastRows board pivot past)');
  once('    (long : Bool) (rows : Nat → Nat)\n    (included','    (long : Bool) (guide : Nat) (rows : Nat → Nat)\n    (included');
  once('pruneRowCycles_removed long rows neighbors','pruneRowCycles_removed long guide rows neighbors');
  once('placement.prune_using free long _','placement.prune_using free long guide _');
  once('before.prune_using world.free long (pastRows','before.prune_using world.free long 0 (pastRows');
  all('(long : Bool := true) :','(long : Bool := true) (guide : Nat := 0) :');
  all('prunedLabels minimal board pivot long','prunedLabels minimal board pivot long guide');
  all('guardedChildren minimal board pivot long','guardedChildren minimal board pivot long guide');
  all('guardedChildren true board pivot long','guardedChildren true board pivot long guide');
  once('placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge long','placement.prune_actual world.free inside (initialMask_member.mpr candidate) edge long guide');
  once('placement.pruned_bundles world symmetric pivot inside ordinary long','placement.pruned_bundles world symmetric pivot inside ordinary long guide');
  once('theorem guardedChildren_preserve {long : Bool}','theorem guardedChildren_preserve {long : Bool} {guide : Nat}');
  once('| expand (pivot : Nat) (long : Bool)','| expand (pivot : Nat) (long : Bool) (guide : Nat)');
  all('expand pivot long =>','expand pivot long guide =>');
  all('∀ board pivot long, Stable board','∀ board pivot long guide, Stable board');
  once('covered board pivot long stable','covered board pivot long guide stable');
  once('have covered (board : Board) (pivot : Nat) (long : Bool) (stable','have covered (board : Board) (pivot : Nat) (long : Bool) (guide : Nat) (stable');
  all('stable.2 pivot inside ready long','stable.2 pivot inside ready long guide');
  const bs=source.indexOf('def bitsAt '), be=source.indexOf('\ndef ',bs+4);
  const bits=source.slice(bs,be);
  once(bits,'');
  const ha=source.indexOf('def headerAt'),he=source.indexOf('def nodes ',ha);
  once(source.slice(ha,he),bits+`\ndef headerAt (data : Bytes) (unit : Nat) := bitsAt data.header (51*unit) 51
def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 1048575
def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 20) &&& 16383
def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 34
`);
  if(p.longest!==17||p.valueWidth!==27||p.unitBits!==51||p.positionWidth!==20)throw Error('table parameters changed');
  function branch(l,r,indent){
    if(l===r){const a=p.levels[l];return `(${a.width}, ${a.start} + ((v >>> ${17-a.width}) - ${a.first}))`;}
    const m=Math.floor((l+r)/2);
    return `if v < ${p.levels[m].end} then\n${indent}  ${branch(l,m,indent+'  ')}\n${indent}else\n${indent}  ${branch(m+1,r,indent+'  ')}`;
  }
  const huff=`def reverseNibble (n : Nat) := (0xf7b3d591e6a2c480 >>> (4*(n &&& 15))) &&& 15

def reverseWindow (n : Nat) :=
  (reverseNibble n <<< 13) ||| (reverseNibble (n >>> 4) <<< 9) |||
    (reverseNibble (n >>> 8) <<< 5) ||| (reverseNibble (n >>> 12) <<< 1) ||| ((n >>> 16) &&& 1)

def symbolSlot (v : Nat) : Nat × Nat :=
  ${branch(0,p.levels.length-1,'  ')}

def wireNat (words : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, pos => do
    let octet := bitsAt words pos 8
    if octet < 128 then return (octet, pos+8)
    let (rest, stop) ← wireNat words fuel (pos+8)
    return ((octet % 128) + 128*rest, stop)

`;
  once('def read (data : Bytes)',huff+'def read (data : Bytes)');
  const start=source.indexOf('  let index := bitsAt data.tags'),end=source.indexOf('  if tag = 22',start);
  once(source.slice(start,end),`  let raw := base+offset\n  let slot := symbolSlot (reverseWindow (bitsAt data.instructions raw 17))\n  let symbol := bitsAt data.tags (27*slot.2) 27\n  let tag := symbol &&& 63\n  let atByte := raw+slot.1\n`);
  all('varint data.instructions 10','wireNat data.instructions 10');
  once('return (.expand (tag%32) (decide (32≤tag)), atByte-base)','return (.expand (tag%32) (decide (32≤tag)) (symbol >>> 6), atByte-base)');
  return source;
}

export function replaceWireTables(src,bank,literals) {
  const begin=src.indexOf('namespace W402.BlockNumbers\n');
  const stop=src.indexOf('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem p0',begin);
  if(begin<0||stop<=begin)throw Error('numerical boundary');
  const raw=literals(bank,[{nodes:1}]).data;
  const fields=Object.hasOwn(bank,'swaps')?'⟨instructions, units, roots, retained, tags, entries, swaps⟩':'⟨instructions, units, roots, retained, tags, entries, first, middle, last⟩';
  if(!raw.includes('⟨instructions, units, roots, retained⟩'))throw Error('physical table constructor');
  return src.slice(0,begin)+raw.replace('⟨instructions, units, roots, retained⟩',fields)+src.slice(stop);
}
