'use strict';

// Ordinary arithmetic-progression geometry on one contiguous board. Coordinates
// are one-based. A proof word selects a positive length-17 row in (step,start)
// order. The children choose each still-available cell in increasing order,
// make its predecessors blue, and forbid any blue cell forced by a red pair.
const fs = require('node:fs');
const crypto = require('node:crypto');

// The producer mutates incidence counts and keeps an explicit reversible stack.
function pure(width,guard,cap){
 const edges=[],through=Array.from({length:width},()=>[]);for(let d=1;16*d<width;d++)for(let a=0;a+16*d<width;a++){const edge=Array.from({length:17},(_,i)=>a+i*d),id=edges.length;edges.push(edge);for(const x of edge)through[x].push(id)}
 const hit=new Uint8Array(edges.length),live=new Uint8Array(edges.length).fill(17),blue=new Uint8Array(width),red=new Uint8Array(width),stack=[],rv=[],tape=new Uint16Array(cap),stats=[0,0,0];let n=0,model=null,cut=false;
 function forbid(c){if(c<0||c>=width||blue[c])return;if(red[c])throw Error("red blocked");blue[c]=1;stack.push(-c-1);for(const j of through[c])live[j]--}
 function color(c){if(blue[c]||red[c])throw Error("bad new red");red[c]=1;stack.push(c+1);for(const j of through[c])hit[j]++;for(const r of rv){forbid(2*r-c);forbid(2*c-r);if((r+c)%2===0)forbid((r+c)/2)}rv.push(c)}
 function undo(k){while(stack.length>k){const v=stack.pop();if(v<0){const c=-v-1;blue[c]=0;for(const j of through[c])live[j]++}else {const c=v-1;if(rv.pop()!==c)throw Error("undo");red[c]=0;for(const j of through[c])hit[j]--}}}
 function visit(){if(n===cap){cut=true;return}let id=-1,min=18;for(let i=0;i<edges.length;i++)if(!hit[i]&&live[i]<min){id=i;min=live[i];if(!min)break}if(id<0){model=rv.map(x=>x+1).sort((a,b)=>a-b);return}tape[n++]=id+1;stats[Math.min(2,min)]++;const cut0=stack.length;for(const c of edges[id]){if(blue[c])continue;const k=stack.length;color(c);visit();undo(k);if(cut||model)break;forbid(c)}undo(cut0)}
 for(const v of guard)color(v-1);visit();if(model){const s=new Set(model);for(const x of guard)if(!s.has(x))throw Error("missing assumed red");for(let d=1;2*d<width;d++)for(let a=1;a+2*d<=width;a++)if(s.has(a)&&s.has(a+d)&&s.has(a+2*d))throw Error("triple");for(const e of edges)if(!e.some(x=>s.has(x+1)))throw Error("blue edge")}
 return{width,guard,cap,n,stats,model,status:model?"model":cut?"bounded":"excluded",tape:model||cut?null:Buffer.from(tape.buffer,0,2*n).toString('base64')};
}

// Independent verifier using integer masks and direct arithmetic. It rebuilds
// all branches without reading the state or data structures of the producer.
function replayPure(width,assume,encoded){const data=Buffer.from(encoded,'base64'),rows=[];for(let d=1;d<Math.ceil(width/16);d++)for(let s=1;s+16*d<=width;s++)rows.push(Array.from({length:17},(_,j)=>s+j*d));const mask=x=>1n<<BigInt(x-1),red=[],masks=rows.map(r=>r.reduce((a,x)=>a|mask(x),0n));let n=0,max=0,stats=[0,0,0];
function add(f,x){if(f&mask(x))throw Error("illegal red "+x);let next=f;for(const y of red){const m=x+y;for(const z of [2*x-y,2*y-x,m%2===0?m/2:0])if(z>0&&z<=width)next|=mask(z)}return next}
function walk(k,r,b){if(n*2>=data.length)throw Error("short");const id=(data[2*n]+data[2*n+1]*256)-1;n++;if(!rows[id]||(masks[id]&r)!==0n)throw Error("unlicensed choice");max=Math.max(max,k);let num=0;for(const x of rows[id])if((b&mask(x))===0n){let nblue=add(b,x);red.push(x);walk(k+1,r|mask(x),nblue);red.pop();b|=mask(x);num++}stats[Math.min(2,num)]++}
let b=0n,r=0n;for(const x of assume){if(x<1||x>width||r&mask(x))throw Error("guard");b=add(b,x);red.push(x);r|=mask(x)}walk(0,r,b);if(2*n!==data.length)throw Error("extra");return{visits:n,conflicts:stats[0],forced:stats[1],split:stats[2],max_depth:max,possible_ap_rows:rows.length}}

// Positive RUP compilation with backward reachability from the final clause.
// Each emitted rule is replayed on the negation of its actual reduced clause.
function compilePure(width,guard,encoded){
 const raw=Buffer.from(encoded,'base64'),clauses=[null],edges=[],triple=new Map();for(let d=1;2*d<width;d++)for(let a=1;a+2*d<=width;a++){const b=a+d,c=b+d;const id=clauses.length;clauses.push([-a,-b,-c]);triple.set(a*1000000+b*1000+c,id)}
 const negCount=clauses.length-1;for(let d=1;16*d<width;d++)for(let a=1;a+16*d<=width;a++){const row=Array.from({length:17},(_,j)=>a+j*d);edges.push(row);clauses.push(row)}
 const base=clauses.length-1,record=[],red=[],given=guard.slice(),redMap=new Set(),mask=Array.from({length:2*width+1},(_,i)=>1n<<BigInt(i)),B=c=>mask[c+width],bit=c=>1n<<BigInt(c-1);let cursor=0;
 function paint(blue,c){if(blue&bit(c))throw Error('invalid red');for(const x of red){const z=x+c;for(const q of [2*x-c,2*c-x,z%2===0?z/2:0])if(q>=1&&q<=width)blue|=bit(q)}return blue}
 function reason(c){let id;for(const a of red){for(const b of [2*c-a,2*a-c,(a+c)/2]){if(!Number.isInteger(b)||b===a||b===c||!redMap.has(b))continue;const x=[a,b,c].sort((u,v)=>u-v);id=triple.get(x[0]*1000000+x[1]*1000+x[2]);if(id)return id}}throw Error('no arithmetic reason')}
 function walk(blue,rmask){if(2*cursor>=raw.length)throw Error('missing');const k=raw[2*cursor]+raw[2*cursor+1]*256-1;cursor++;const edge=edges[k];if(!edge||edge.some(x=>rmask&bit(x)))throw Error('bad edge');const l0=given.length,initial=new Set(given),proof=[];let ban=blue;
 for(const x of edge){if(!(ban&bit(x))){const nb=paint(ban,x);red.push(x);redMap.add(x);given.push(x);const j=walk(nb,rmask|bit(x));given.pop();red.pop();redMap.delete(x);proof.push(j);given.push(-x);ban|=bit(x)}else if(!initial.has(-x))proof.push(reason(x))}
 given.length=l0;proof.push(negCount+k+1);
 const facts=new Map(given.map(v=>[v,B(v)])),hints=[];let req;
 for(const j of proof){const c=clauses[j];let unit=0,count=0,sat=false,need=0n;for(const literal of c){if(facts.has(literal)){sat=true;break}const old=facts.get(-literal);if(old===undefined){unit=literal;count++}else need|=old}if(sat)continue;if(count>1)throw Error('non-unit generated '+j);hints.push(j);if(!count){req=need;break}facts.set(unit,need)}
 if(req===undefined)throw Error('no contradiction');const learnt=given.filter(x=>Boolean(req&B(x))).map(x=>-x);const reducedFacts=new Set(learnt.map(x=>-x)),actual=[];let ended=false;
 for(const h of hints){const row=clauses[h];if(row.some(x=>reducedFacts.has(x)))continue;const left=row.filter(x=>!reducedFacts.has(-x));if(left.length>1)continue;actual.push(h);if(!left.length){ended=true;break}reducedFacts.add(left[0])}
 if(!ended)throw Error('unsound reduced dependency');const cid=clauses.length;clauses.push(learnt);record.push(actual);return cid}
 let b=0n,r=0n;for(const x of guard){b=paint(b,x);red.push(x);redMap.add(x);r|=bit(x)}const final=walk(b,r);if(cursor*2!==raw.length)throw Error('trailing');const live=new Set([final]);for(let id=final;id>base;id--)if(live.has(id))for(const h of record[id-base-1])if(h>base)live.add(h);
 let count=0,refs=0;const map=new Map(),data=[];for(let id=base+1;id<=final;id++)if(live.has(id)){const hints=record[id-base-1],current=base+count+1;map.set(id,current);const giv=new Set(clauses[id].map(x=>-x));let empty=false;for(const h of hints){const c=clauses[h];if(c.some(x=>giv.has(x)))throw Error('satisfied independent');const open=c.filter(x=>!giv.has(-x));if(open.length===1)giv.add(open[0]);else if(open.length===0)empty=true;else throw Error('non-unit independent')}if(!empty)throw Error('missing conflict');const renamed=hints.map(j=>j<=base?j:map.get(j));data.push([current,...clauses[id],0,...renamed,0].join(' '));refs+=hints.length;count++}
 return{base,root:clauses[final],visits:cursor,replay_additions:count,positive_hints:refs,body:data.join('\n')+'\n'}
}

function main() {
  const [requestFile, prefix, option] = process.argv.slice(2);
  if (!requestFile || !prefix) {
    throw new Error('usage: node pure_geometry.cjs input.json out-prefix [--lrat]');
  }
  const { width, guard, cap } = JSON.parse(fs.readFileSync(requestFile, 'utf8'));
  if (!Number.isInteger(width) || width < 17 || width > 279 || !Number.isInteger(cap) || cap < 1) {
    throw new Error('invalid dimensions');
  }
  if (new Set(guard).size !== guard.length || !guard.every(x => Number.isInteger(x) && 1 <= x && x <= width)) {
    throw new Error('invalid positive guard');
  }
  const result = pure(width, guard, cap);
  const encoded = result.tape;
  delete result.tape;
  if (encoded) {
    const bytes = Buffer.from(encoded, 'base64');
    result.replay = replayPure(width, guard, encoded);
    result.sha256 = crypto.createHash('sha256').update(bytes).digest('hex');
    fs.writeFileSync(prefix + '.u16', bytes);
    if (option === '--lrat') {
      const proof = compilePure(width, guard, encoded);
      const body = proof.body;
      delete proof.body;
      proof.sha256 = crypto.createHash('sha256').update(body).digest('hex');
      proof.bytes = Buffer.byteLength(body);
      fs.writeFileSync(prefix + '.lrat', body);
      result.lrat = proof;
    }
  }
  fs.writeFileSync(prefix + '.json', JSON.stringify(result,null,2) + '\n');
}
if (require.main === module) main();
module.exports = { pure, replayPure, compilePure };
