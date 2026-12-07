import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { checkCandidate, literalBytes } from '../../matrix-relabel/root/read-lean.mjs';
import { replayFast } from './traversal.mjs';
import { selectPrefixes } from './select.mjs';

const read = path => readFileSync(new URL(path,import.meta.url),'utf8');
const baseline = read('../../matrix-relabel/root/candidate.lean');
const earlier = JSON.parse(read('../../matrix-relabel/root/source.json'));
if (createHash('sha256').update(baseline).digest('hex')!==earlier.source_sha256) throw Error('Root candidate changed');
const verified = checkCandidate(baseline,earlier.decoders);
if (JSON.stringify(verified)!==JSON.stringify(earlier.independent_replay)) throw Error('Original root certificate failed');

const data=literalBytes(baseline,earlier.decoders);
const tagLookup=baseline.match(/let tag := if index=31[\s\S]*?\(0x([0-9a-f]+) >>>/)[1];
const instructions=[];
const calls=[];
let ordinary=-1;
let escaped=0;
replayFast(data,1063,{tagLookup},{
  embedding(){}, // The complete physical copy check above used these identical bytes.
  instruction(position,tag,escape) {
    const expands = ![22,23,24,25].includes(tag);
    if(expands) ordinary++;
    if(escape) escaped++;
    instructions[position]=[tag,expands?ordinary:-1];
  },
  geometry(rows,pivot,first,before,after,visits) {
    if(first===null) calls.push([ordinary,rows,pivot,first,before,after,visits]);
  }
});

function codes(freq){let nodes=[...freq].map(([symbol,weight])=>({symbol,weight,min:symbol}));while(nodes.length>1){nodes.sort((a,b)=>a.weight-b.weight||a.min-b.min);let a=nodes.shift(),b=nodes.shift();nodes.push({weight:a.weight+b.weight,min:Math.min(a.min,b.min),left:a,right:b})}let widths=new Map;function walk(v,d){if(v.symbol!==undefined)widths.set(v.symbol,d);else{walk(v.left,d+1);walk(v.right,d+1)}}walk(nodes[0],0);return widths}

for(const depth of [2,3,4,5]) {
  const chosen=new Map();
  let saved=0,wide=0,maximum=0;
  for(const item of calls) {
    const record=selectPrefixes(item,depth);
    if(record.saved) chosen.set(record.at,record.mask+1);
    if(record.mask===-1) wide++;
    maximum=Math.max(maximum,record.width);
    saved+=record.saved;
  }
  const freq=new Map();
  for(const [tag,ordinary] of instructions) {
    const symbol=tag+64*(chosen.get(ordinary)||0);
    freq.set(symbol,(freq.get(symbol)||0)+1);
  }
  const lengths=codes(freq);
  const total=[...freq].reduce((s,[v,n])=>s+n*lengths.get(v),0);
  const symbolBits=Math.ceil(Math.log2(1+Math.max(...freq.keys())));
  const symbolBytes=Math.ceil(freq.size*symbolBits/8);
  const originalTagBytes=data.tags.length+escaped+24;
  const result={depth,activated:chosen.size,fixed_exclusions:wide,max_width:maximum,
    remaining_visits:verified.traversal.pruneVisits-saved,huffman_bytes:Math.ceil(total/8),
    symbols:freq.size,stored_symbol_bits:symbolBits,delta:Math.ceil(total/8)+symbolBytes-originalTagBytes,
    huffman_max:Math.max(...lengths.values())};
  console.log(JSON.stringify(result));
  if(depth>=4) {
    const prior=JSON.parse(read('experiments.json')).retained_prefix_costs.find(x=>x.depth===depth);
    if(JSON.stringify(result)!==JSON.stringify(prior)) throw Error('Changed branch selection');
  }
}
