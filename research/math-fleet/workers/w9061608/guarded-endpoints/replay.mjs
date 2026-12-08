import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [archiveRoot, input, output] = process.argv.slice(2);
if (!archiveRoot || !input || !output) throw Error('usage: node replay.mjs W402_COMPLETE TWO_ROTATION_LEAN OUTPUT');
const here = dirname(fileURLToPath(import.meta.url));
const digest = data => createHash('sha256').update(data).digest('hex');
const archive = pathToFileURL(resolve(archiveRoot, 'direct') + '/');
const { verifyDirect } = await import(new URL('verify.mjs', archive));
const { expandBank } = await import(new URL('packed/permutations.mjs', archive));
const { unpackWire } = await import(new URL('packed/wire.mjs', archive));

function readPackets(source, profiles) {
  const out = [];
  const blocks = source.split(/^namespace W402\.LongestPath\.Fixed\.P(\d\d)$/m);
  for (let i = 1; i < blocks.length; i += 2) {
    const order = Number(blocks[i]), block = blocks[i+1];
    const line = block.match(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?([^\n]+)/m)[1];
    const pages = Array.from(line.matchAll(/(0x[\da-f]+)(?: <<< (\d+))?/g),
      match => BigInt(match[1]) << BigInt(match[2] || 0));
    const trees = block.match(/⟨page, ([^⟩]+)⟩/)[1].split(', ').map(BigInt);
    let offset = 0;
    function bit() {
      const page = pages[Math.floor(offset / 4096)];
      if (page === undefined) throw Error('out-of-range packet read');
      const value = Number((page >> BigInt(4095 - offset % 4096)) & 1n);
      offset++;
      return value;
    }
    function symbol(tree) {
      let node = 0;
      for (let depth = 0; depth < 32; depth++) {
        const child = Number((tree >> BigInt(8 * (2 * node + bit()))) & 255n);
        if (child < 128) return child;
        node = child - 128;
      }
      throw Error('invalid Huffman tree');
    }
    function natural(tree) {
      const width = symbol(tree);
      let value = 1n;
      for (let j = 0; j < width; j++) value = 2n * value + BigInt(bit());
      return value - 1n;
    }
    const events = [];
    for (let e = 0; e < profiles[order - 3].nodes; e++) {
      const op = symbol(trees[0]);
      if (op === 23) events.push({op, old: natural(trees[1]), map: natural(trees[2])});
      else {
        const keep = natural(trees[4]), paths = [];
        if (50 <= op && op < 75) {
          const count = natural(trees[3]);
          paths.push(count);
          for (let p = 0; p < Number(count); p++) paths.push(natural(trees[3]));
        } else if (26 <= op && op < 50) paths.push(natural(trees[3]));
        events.push({op, keep, paths});
      }
    }
    out.push({order, trees, pages, events, end: offset});
  }
  return out;
}

function pathCodes(e) {
  if(e.op>=75)return [0n];
  if(e.op>=50){if(e.paths.length!==1+Number(e.paths[0]))throw Error('bad route count');return e.paths.slice(1);}
  return e.op>=26?e.paths:[];
}
function pivotOf(e){return e.op-(e.op>=75?75:e.op>=50?50:e.op>=26?26:2);}
function reencodePivot(u,keep,codes){
  if(!codes.length)return {op:2+u,keep,paths:[]};
  if(codes.length===1)return codes[0]===0n?{op:75+u,keep,paths:[]}:{op:26+u,keep,paths:codes};
  return {op:50+u,keep,paths:[BigInt(codes.length),...codes]};
}
function graphPath(rows,order,u,code){
  const linked=(a,b)=>Boolean(rows[a]&(1<<b));
  const right=(p)=>{
    const ways=[];
    for(let i=0;i<p.length-2;i++)if(linked(p.at(-1),p[i]))ways.push([...p.slice(0,i+1),...p.slice(i+1).reverse()]);
    return ways;};
  const all=(p)=>{
    const ways=right(p);
    for(let i=2;i<p.length;i++)if(linked(p[0],p[i]))ways.push([...p.slice(0,i).reverse(),...p.slice(i)]);
    return ways;};
  const endpoint=p=>p[0]===u||p.at(-1)===u;
  function finish(p,n){
    if(endpoint(p))return p;
    if(!n)return null;
    for(const child of all(p)){const q=finish(child,n-1);if(q)return q;}
    return null;
  }
  let p=Array.from({length:order},(_,i)=>i);
  for(let fuel=128;fuel>0;fuel--){
    if(code===0n)return u<order?(finish(p,2)??[]):p;
    const options=u<order?all(p):[p.slice().reverse(),...right(p)];
    if(!options.length)return [];
    const n=BigInt(options.length), rest=code-1n;
    p=options[Number(rest%n)];code=rest/n;
  }
  return [];
}
function stripPaths(packet,wire,bank,verify){
  const order=packet.order,events=packet.events.slice();
  const count={order,nodes:0,pivots:0,routesBefore:0,routesAfter:0,pivotsChanged:0,
    oldCandidatesCompared:0,archiveRouteCandidatesCompared:0,freshDecisionsCompared:0,
    lengthZero:0,allSupportsSpanning:0};
  const pc=n=>{let d=0;for(let t=n;t;t&=t-1)d++;return d;};
  const run=verify(order,wire,bank,{pivot(event,u,rows,marks,archived){
    const e=packet.events[event];if(e.op===23||u!==pivotOf(e))throw Error('incorrect pivot');
    count.pivots++;
    const codes=pathCodes(e);
    const ends=p=>p.length===order&&new Set(p).size===order&&p.every((v,i)=>v>=0&&v<order&&v<rows.length&&(!i||(rows[p[i-1]]&(1<<v))))
      ? ((1<<p[0])|(1<<p.at(-1))):0;
    const hazard=rows.reduce((a,r,i)=>pc(r)>=4?a|(1<<i):a,marks);
    let allow=0;
    for(let v=0;v<rows.length;v++){
      if(v===u||rows[u]&(1<<v))continue;
      if((marks&(1<<v))&&pc(rows[v])>=2||pc(rows[v])>=3&&(rows[v]&hazard))continue;
      allow|=1<<v;
    }
    const within=(1<<order)-1,validFlags=mask=>u<order?mask&(1<<u):mask;
    function decisions(mask){
      const pivot=Boolean(mask&(1<<u));
      const old=allow & (pivot?within:-1) & (u<order?-1:~mask);
      const fresh=rows.length<21&&!pivot;
      return [old,fresh];
    }
    const same=(a,b)=>a[0]===b[0]&&a[1]===b[1];
    const paths=codes.map(c=>graphPath(rows,order,u,c));
    const masks=paths.map(ends);count.lengthZero+=masks.filter(m=>!m).length;
    const union=xs=>xs.reduce((a,b)=>a|b,0);
    const flagMask=validFlags(union(masks));
    const observed={oldCalls:0,oldPaths:0,guardCalls:0,guardPaths:0};
    const value=(index,guarded)=>{
      const yes=Boolean(flagMask&(1<<index));
      observed[guarded?'guardCalls':'oldCalls']++;
      if(yes)observed[guarded?'guardPaths':'oldPaths']++;
      return yes;
    };
    const evaluate=guarded=>{
      let memo;
      function pivotFlag(){
        if(!guarded)return value(u,false);
        if(memo===undefined)memo=value(u,true);
        return memo;
      }
      let retained=0;
      for(let v=0;v<rows.length;v++){
        if(!(allow&(1<<v)))continue;
        const good=guarded? (v<order||!pivotFlag())&&(u<order||!value(v,true)):
          (!pivotFlag()||v<order)&&(!value(v,false)||u<order);
        if(good)retained|=1<<v;
      }
      return [retained,rows.length<21&&!pivotFlag()];
    };
    const required=decisions(flagMask);
    if(!same(evaluate(false),required)||!same(evaluate(true),required))throw Error('guarded geometry changed');
    for(const [k,n] of Object.entries(observed))count[k]=(count[k]??0)+n;
    count.oldPathEdges=(count.oldPathEdges??0)+(order-1)*observed.oldPaths;
    count.guardPathEdges=(count.guardPathEdges??0)+(order-1)*observed.guardPaths;
    if(!same(required,decisions(union(archived.map(ends)))))throw Error('reference exposure decisions differ');
    count.archiveRouteCandidatesCompared+=rows.length;count.routesBefore+=codes.length;
    const selected=codes.map((_,i)=>i);
    for(const index of selected.slice().reverse()){
      const proposal=selected.filter(i=>i!==index);
      const actual=decisions(validFlags(union(proposal.map(i=>masks[i]))));
      if(same(actual,required))selected.splice(selected.indexOf(index),1);
    }
    const kept=selected.map(i=>codes[i]);
    const test=decisions(validFlags(union(kept.map(c=>ends(graphPath(rows,order,u,c))))));
    if(!same(test,required))throw Error('removal changed a child');
    count.oldCandidatesCompared+=rows.length;count.freshDecisionsCompared++;count.routesAfter+=kept.length;
    if(kept.length!==codes.length){count.pivotsChanged++;events[event]=reencodePivot(u,e.keep,kept);}
    if(rows.length===order&&order===21){count.allSupportsSpanning++;if(kept.length)throw Error('spanning route survives');}
  }});
  count.nodes=run.nodes;return {events,count};
}
const original=readFileSync(input, 'utf8');
if(digest(original)!=='4612acbe7c1d326e9b83bab71b76cf7418488976f83834c5f4a32ba9c573b71b')throw Error('unexpected graph proof');
const profile=JSON.parse(readFileSync(join(here, '../coordinate-tables/profile.json')));
const orders=[];
for(const packet of readPackets(original,profile.orders)){
  const file='packed/order'+String(packet.order).padStart(2,'0')+'.json';
  const data=JSON.parse(readFileSync(new URL(file,archive)));
  const inputWire=unpackWire(Buffer.from(data.wire,'base64'));
  const bank=expandBank(packet.order,Buffer.from(data.bank,'base64'));
  orders.push(stripPaths(packet,inputWire,bank,verifyDirect).count);
}
const totals=Object.fromEntries(Object.keys(orders[0]).filter(k=>k!=='order').map(k=>[k,orders.reduce((a,r)=>a+r[k],0)]));
const report={totals,orders};
if(JSON.stringify(report)!==JSON.stringify(JSON.parse(readFileSync(join(here,'profile.json')))))throw Error('physical replay differs');
let source=original;
for(const [a,b] of JSON.parse(readFileSync(join(here,'edits.json')))){
  if(source.split(a).length!==2)throw Error('nonunique source edit');
  source=source.replace(a,b);
}
if(digest(source)!=='3fb9af205251996c18ef3dfa3a483ab117b36463cc12f5d57495a54412c50481'||Buffer.byteLength(source)!==522862)throw Error('unexpected standalone candidate');
mkdirSync(output,{recursive:true});
writeFileSync(join(output,'Candidate.lean'),source);
writeFileSync(join(output,'profile.json'),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify({sha256:digest(source),bytes:Buffer.byteLength(source),totals}));
