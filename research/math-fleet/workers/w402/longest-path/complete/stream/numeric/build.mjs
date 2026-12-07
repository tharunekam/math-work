import {mkdirSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {inspectOrder} from './inspect.mjs';

function tree(values, magnitude) {
  const count = new Map(), codes = new Map(), edges = [];
  const symbol = x => magnitude ? Math.floor(Math.log2(x+1)) : x;
  for (const n of values) {const k=symbol(n);count.set(k,(count.get(k)??0)+1);}
  const forest=[...count].map(([k,n])=>({k,n,first:k}));
  if(!forest.length)forest.push({k:0,n:0,first:0});
  while(forest.length>1){
    forest.sort((a,b)=>a.n-b.n||a.first-b.first);
    const a=forest.shift(),b=forest.shift();
    forest.push({a,b,n:a.n+b.n,first:Math.min(a.first,b.first)});
  }
  function descend(node,c,width) {
    if('k' in node){codes.set(node.k,[c,width]);return node.k;}
    const at=edges.length/2;
    if(at>=128)throw Error('Huffman tree exceeds node width');
    edges.push(0,0);
    edges[2*at]=descend(node.a,2*c,width+1);
    edges[2*at+1]=descend(node.b,2*c+1,width+1);
    return 128+at;
  }
  if('k' in forest[0]) {const k=forest[0].k;edges.push(k,k);codes.set(k,[0,1]);}
  else descend(forest[0],0,0);
  return {table:edges.reduceRight((acc,b)=>256n*acc+BigInt(b),0n),symbol,codes};
}

export function materialize(order, inspected){
  const rows=inspected.rows, lanes=[[],[],[],[]];for(const row of rows)for(const [j,x]of row){
    if(x>BigInt(Number.MAX_SAFE_INTEGER))throw Error('field width');
    lanes[j].push(Number(x));}
  const trees=lanes.map((values,i)=>tree(values,i!==0)),bytes=[],probes=[], meta=[];
  let bits=0,word=0,hi=0;
  function put(value,width){for(let i=width-1;i>=0;i--){word=word*2+((value>>>i)&1);bits++;if(++hi===8){bytes.push(word);word=0;hi=0;}}}
  for(let i=0;i<rows.length;i++){
    const row=rows[i],start=bits;
    for(const [j,b]of row){const x=Number(b),book=trees[j],k=book.symbol(x);put(...book.codes.get(k));if(j)put(x+1-2**k,k);}
    if(i===0||i===Math.floor(rows.length/2)||i===rows.length-1)probes.push({i,start,end:bits});
  }
  if(hi)bytes.push(word<<(8-hi));
  if(bytes.length!==inspected.summary.rawBytes)throw Error('encoder length changed');
  function readBit(at){if(at>=bits)throw Error('exhausted encoded stream');return (bytes[Math.floor(at/8)]>>>(7-at%8))&1;}
  let at=0;
  function read(lane){
    let node=0,k=128;
    for(let fuel=0;fuel<32&&k>=128;fuel++){k=Number((trees[lane].table>>BigInt(8*(2*node+readBit(at++))))&255n);node=k-128;}
    if(k>=128)throw Error('invalid tree');
    if(!lane)return k;
    let v=1;for(let i=0;i<k;i++)v=2*v+readBit(at++);return v-1;
  }
  for(const [i,original]of rows.entries()){
    const fields=[],take=lane=>{const value=read(lane);fields.push([lane,value]);return value;};
    const before=at, op=take(0);let lean;
    if(op===23){const d=take(1),code=take(2),old=d%2?i-1-Math.floor(d/2):d/2;lean='.copy '+old+' '+code;}
    else{
      const pivot=op>=75?op-75:op>=50?op-50:op>=26?op-26:op-2;
      const routes=op>=75?[0]:op>=50?Array.from({length:take(3)},()=>take(3)):op>=26?[take(3)]:[];
      lean='.pivot '+pivot+' ['+routes.join(',')+']';
    }
    if(fields.length!==original.length||fields.some(([j,x],k)=>original[k][0]!==j||original[k][1]!==BigInt(x)))throw Error('numeric instruction mismatch');
    const probe=probes.find(p=>p.i===i);if(probe){if(probe.start!==before||probe.end!==at)throw Error('record boundary');meta.push({...probe,lean});}
  }
  if(at!==bits)throw Error('unused instruction bits');
  const pages=[];for(let i=0;i<bytes.length;i+=512)pages.push('0x'+bytes.slice(i,i+512).reverse().map(x=>x.toString(16).padStart(2,'0')).join(''));
  function node(a,b){if(a+1===b)return pages[a];const mid=(a+b)>>>1;return '(if i < '+mid+' then '+node(a,mid)+' else '+node(mid,b)+')';}
  const tag=String(order).padStart(2,'0'),ns='W402.LongestPath.Adaptive.P'+tag;
  const page='namespace '+ns+'\n\nprivate def page ('+(pages.length===1?'_i':'i')+' : Nat) : Nat :=\n  '+node(0,pages.length)+'\n\ndef packet : W402.LongestPath.Adaptive.Packet :=\n  ⟨page, '+trees.map(t=>'0x'+t.table.toString(16)).join(', ' )+'⟩\n\n';
  const ground='import NumericBridge\n\n'+page+'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : (packet.visit '+order+').isSome = true := by\n  decide +kernel\n\nend '+ns+'\n\n#print axioms '+ns+'.checked\n';
  const fixtures='import NumericStream\n\n'+page+meta.map((m,j)=>'theorem fixture'+j+' : packet.step '+m.i+' '+m.start+' = ('+m.lean+', '+m.end+') := by decide +kernel').join('\n')+'\n\nend '+ns+'\n\n'+meta.map((_,j)=>'#print axioms '+ns+'.fixture'+j).join('\n')+'\n';
  return {bytes,ground,fixtures};
}
export function build(dir){
  mkdirSync(dir,{recursive:true});const records=[];
  for(let n=3;n<=21;n++){
    const original=inspectOrder(n), result=materialize(n,original), tag=String(n).padStart(2,'0');
    const digest=s=>createHash('sha256').update(s).digest('hex');
    writeFileSync(join(dir,'Packet'+tag+'.lean'),result.ground);
    writeFileSync(join(dir,'Codec'+tag+'.lean'),result.fixtures);
    records.push({...original.summary,source_sha256:digest(result.ground),fixture_sha256:digest(result.fixtures),wire_sha256:digest(Uint8Array.from(result.bytes))});
  }
  return records;
}
if(process.argv[1]&&import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop()))console.log(JSON.stringify(build(process.argv[2]),null,2));
