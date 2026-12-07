import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { replayFast } from './physical.mjs';

const read = (name) => readFileSync(new URL(name, import.meta.url), 'utf8');

function evaluate(tree, value) {
  while (Array.isArray(tree)) {
    const [pivot, left, right] = tree;
    tree = value < pivot ? left : right;
  }
  return tree;
}

function parseTree(body) {
  const lines = (body + '  else 0\n').trim().split('\n').map(line => line.trim());
  let cursor = 0;
  function expression() {
    const line = lines[cursor++];
    if (/^(?:0|0x[0-9a-f]+)$/.test(line)) return BigInt(line);
    const test = line.match(/^if i < (\d+) then$/);
    if (!test) throw Error('Malformed limb condition: ' + line);
    const left = expression();
    const delimiter = lines[cursor++];
    if (delimiter === 'else 0') return [Number(test[1]), left, 0n];
    if (delimiter !== 'else') throw Error('Malformed limb branch: ' + delimiter);
    return [Number(test[1]), left, expression()];
  }
  const tree = expression();
  if (cursor !== lines.length) throw Error('Trailing limb branch');
  return tree;
}

export function literalBytes(source, sizes) {
  const start = source.indexOf('namespace W402.BlockNumbers\n');
  const stop = source.indexOf('private theorem p0 : Covered', start);
  if (start < 0 || stop < start) throw Error('Missing numerical proof');
  const region = source.slice(start, stop);
  const pattern = /^noncomputable def (\w+) \(i : Nat\) : Nat :=\n([\s\S]*?)^  else 0\n/gm;
  const out = {};
  for (const [,name,body] of region.matchAll(pattern)) {
    if (!Object.hasOwn(sizes, name)) continue;
    if (Object.hasOwn(out, name)) throw Error('Duplicate table: ' + name);
    const length = sizes[name];
    const tree = parseTree(body);
    const limbs = Math.ceil(length / 1024);
    if (tree[0] !== limbs) throw Error('Incorrect limb count: ' + name);
    const bytes = [];
    for (let i = 0; i < limbs; i++) {
      let value = evaluate(tree, i);
      for (let j = 0; j < 1024; j++) {
        const byte = Number(value & 255n);
        if (1024*i+j < length) bytes.push(byte);
        else if (byte !== 0) throw Error('Nonzero final padding');
        value >>= 8n;
      }
      if (value !== 0n) throw Error('Oversized limb');
    }
    if (evaluate(tree, limbs) !== 0n || evaluate(tree, limbs+1) !== 0n)
      throw Error('Invalid out-of-range limb');
    out[name] = bytes;
  }
  if (Object.keys(out).length !== Object.keys(sizes).length) throw Error('Missing byte table');
  return out;
}

function getBits(data, offset, width) {
  let result = 0;
  for (let i = 0; i < width; i++) {
    result += ((data[(offset+i) >>> 3] >>> ((offset+i) & 7)) & 1) * 2**i;
  }
  return result;
}

function exchange(bits, mask, distance) {
  const toggles = (bits ^ (bits >> distance)) & mask;
  return bits ^ toggles ^ (toggles << distance);
}

function boardBits(rows) {
  return rows.reduce((bits,row,i) => bits | (BigInt(row) << BigInt(22*i)), 0n);
}

function readNamedWindow(source, name, next) {
  const start=source.indexOf('def '+name+' (v : Nat) : Nat × Nat :=\n');
  const end=source.indexOf('\ndef '+next+' ',start);
  if(start<0||end<=start)throw Error('Missing canonical prefix decoder');
  const lines=source.slice(start,end).split('\n').slice(1).map(line=>line.trim()).filter(Boolean);
  let cursor=0;
  function expression(){
    const line=lines[cursor++];
    const test=line.match(/^if v < (\d+) then$/);
    if(test){
      const left=expression();
      if(lines[cursor++]!=='else')throw Error('Missing decoder right branch');
      return {top:Number(test[1]),left,right:expression()};
    }
    const leaf=line.match(/^\((\d+), (\d+) \+ \(\(v >>> (\d+)\) - (\d+)\)\)$/);
    if(!leaf)throw Error('Unexpected decoder terminal '+line);
    return {width:Number(leaf[1]),start:Number(leaf[2]),shift:Number(leaf[3]),first:Number(leaf[4])};
  }
  const tree=expression();
  if(cursor!==lines.length)throw Error('Unmatched prefix decoder input');
  return function(value){
    let node=tree;
    while(node.left)node=value<node.top?node.left:node.right;
    return [node.width,node.start+Math.max(0,(value>>>node.shift)-node.first)];
  };
}

function readTables(source){
  const head=source.match(/let slot := symbolSlot \(\(reverseWindow \(bitsAt data.instructions raw 17\)\) >>> (\d+)\)\n  let symbol := bitsAt data.tags \((\d+)\*slot.2\) (\d+)/);
  const rank=source.match(/let slot := rankSlot \(\(reverseWindow \(bitsAt data.instructions pos 17\)\) >>> (\d+)\)\n    let rank := bitsAt data.tags \((\d+)\+(\d+)\*slot.2\) (\d+)/);
  if(!head||!rank||head[2]!==head[3]||rank[3]!==rank[4])throw Error('Unexpected rank bank expressions');
  const tag={base:0,width:17-Number(head[1]),bits:Number(head[2]),slot:readNamedWindow(source,'symbolSlot','rankSlot')};
  const words={base:Number(rank[2]),width:17-Number(rank[1]),bits:Number(rank[3]),slot:readNamedWindow(source,'rankSlot','readRanks')};
  const required=['pruneRanks rows 6 9 ⟨start, used⟩ (unpackRanks 5 (guide-1)) targets','(rank+1+(tail.1 <<< 8), tail.2)','((words &&& 255)-1) :: unpackRanks fuel (words >>> 8)','let (words, stop) := readRanks data (count-1) atByte','return (.expand (tag%32) (decide (32≤tag)) (words+1), stop-base)','(word % choices.length)','(word / choices.length)'];
  const take = (open, close) => {
    const a=source.indexOf(open), b=source.indexOf(close,a+open.length);
    if(a<0||b<=a||source.indexOf(open,a+open.length)>=0)throw Error('Ambiguous '+open);
    return source.slice(a,b);
  };
  const state=take('def rankState ', 'theorem rankState_member ');
  if(!state.includes('match chooseVertex (word % choices.length) choices with')||
      !state.includes('rankState rows depth ⟨w, p.used ||| 2^w⟩ (word / choices.length)'))throw Error('Physical mixed-radix algorithm changed');
  const realize=take('def pruneRanks ', 'theorem pruneRanks_removed ');
  if(!realize.includes('match rankState rows depth p word with')||!realize.includes('some q => pruneRows rows tail q.vertex q.used targets')||!realize.includes('pruneRanks rows depth tail p rest next'))throw Error('Rank continuation changed');
  if(required.some(k=>!source.includes(k)))throw Error('Ranked traversal source changed');
  return {tag,rank:words};
}
function checkSparse(source, sizes, data) {
  const models=readTables(source);
  const dictionary=source.slice(source.indexOf('def embeddingBits '),source.indexOf('def test (data : Bytes)'));
  const fragments=['bitsAt data.entries (30*number) 30','bitsAt data.first (50*(entry &&& 511)) 50','bitsAt data.middle (25*((entry >>> 9) &&& 2047)) 25','bitsAt data.last (30*(entry >>> 20)) 30','first ||| (middle <<< 50) ||| (last <<< 75)','vertex ^^^ ((changes >>> (5*vertex)) &&& 31)'];
  if(fragments.some(s=>!dictionary.includes(s)))throw Error('Prior sparse image declaration changed');
  const checks={embeddings:0,marked:0,reversed:0,checked_directed_edges:0};
  function embedding(small,large,id){
    if(id<0 || !Number.isSafeInteger(id) || 30*(id+1)>data.entries.length*8)throw Error('Invalid sparse image index');
    const header=getBits(data.entries,30*id,30);
    const first=BigInt(getBits(data.first,50*(header&511),50));
    const middle=BigInt(getBits(data.middle,25*((header>>>9)&2047),25));
    const last=BigInt(getBits(data.last,30*(header>>>20),30));
    const changes=first|(middle<<50n)|(last<<75n);
    const image=small.map((_,i)=>i^Number(changes>>BigInt(5*i)&31n));
    if(image.some(v=>v<0 || v>=large.length) || new Set(image).size!==small.length || image[0]+image[1]!==1)throw Error('Invalid sparse realization');
    for(let i=0;i<small.length;i++)for(let row=small[i];row;){
      const v=31-Math.clz32(row);row ^= 1<<v;
      if(!(large[image[i]]&(1<<image[v])))throw Error('Missing transported sparse edge');
      checks.checked_directed_edges++;
    }
    checks.embeddings++;checks[image[0]===0?'marked':'reversed']++;
  }
  const traversal=replayFast(data,1063,models,{embedding});
  delete traversal.positiveEdges;
  return {tables:sizes,checks,traversal};
}

export function verifyRankCandidate(source,sizes){return checkSparse(source,sizes,literalBytes(source,sizes));}
