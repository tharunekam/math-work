/** Authenticate and replay an original 90-site refutation using only the
 * local bounds certified by its sparse deletion graph. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';

function compactRequests(left,population,capacity) {
  const initial=BigInt(left), full=(1n<<90n)-1n, table=[];
  for(let j=0;j<90;j++){
    const rows=[];
    for(let d=1;2*d<=j&&j+d<90;d++)rows.push([(1n<<BigInt(j))|(1n<<BigInt(j-d))|(1n<<BigInt(j-2*d)),1n<<BigInt(j+d)]);
    table.push(rows);
  }
  function apply(past,forbidden,j){for(const [required,excluded] of table[j])if((past&required)===required)forbidden|=excluded;return forbidden;}
  const required=new Map();
  const constraints={states:0,blocked_sites:0,pruned:0,free_population_leaves:0,table_leaves:0,empty:0,max_depth:0};
  let bans=0n;for(let j=0;j<45;j++)bans=apply(initial,bans,j);
  function cheap(m){return Math.min(14,popcount(m));}
  function record(m,b){if(cheap(m)>b)required.set(m,Math.min(b,required.get(m)??23));}
  function visit(j,prior,ban,need){
    constraints.states++;constraints.max_depth=Math.max(constraints.max_depth,j);
    if(need===0)throw Error('41 selected physical sites');
    if(j===90){constraints.empty++;return;}
    const len=90-j,avail=(full^ban)>>BigInt(j);
    let a,b;
    if(len<=23){a=Number(avail);b=0;}
    else {const head=len-23;a=Number(avail&((1n<<BigInt(head))-1n));b=Number(avail>>BigInt(head));}
    const ca=capacity[a],cb=capacity[b];
    if(ca+cb<need){
      constraints.pruned++;
      if(cheap(a)+cheap(b)<need){constraints.free_population_leaves++;return;}
      constraints.table_leaves++;
      let ga=ca,gb=cb,slack=need-1-ca-cb;
      const da=cheap(a)-ca,db=cheap(b)-cb;
      if(da>=db){const u=Math.min(slack,da);ga+=u;gb+=Math.min(slack-u,db);}
      else {const u=Math.min(slack,db);gb+=u;ga+=Math.min(slack-u,da);}
      record(a,ga);record(b,gb);return;
    }
    const bit=1n<<BigInt(j);visit(j+1,prior,ban,need);
    if(!(ban&bit)){const p=prior|bit;visit(j+1,p,apply(p,ban,j),need-1);}
    else constraints.blocked_sites++;
  }
  visit(45,initial,bans,41-population);
  return {required,constraints};
}

function unaryDAG(requests,cap){
 const cache=new Map(),ordered=[],stats={roots:requests.size,primitive:0,one_point:0,progression:0,edges:0};
 function visit(m,b){
   const key=m*24+b;if(cache.has(key))return cache.get(key);
   let row;
   if(Math.min(14,popcount(m))<=b){stats.primitive++;row=[m,b];}
   else {
     if(cap[m]>b)throw Error('unattainable bound');
     let best=null;
     for(let bits=m;bits;bits&=bits-1){
       const bit=bits&-bits,smaller=m^bit;
       if(cap[smaller]>=b)continue;
       const score=(cache.has(smaller*24+b-1)?100:0)+b-cap[smaller];
       if(!best||score>best[0])best=[score,31-Math.clz32(bit),smaller];
     }
     if(best){const [,point,smaller]=best;row=[m,b,0,point,visit(smaller,b-1)];stats.one_point++;stats.edges++;}
     else{
       const options=[];
       for(let d=1;3*d<23;d++)for(let hits=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));hits;hits&=hits-1){
         const a=31-Math.clz32(hits&-hits),cs=Array.from({length:4},(_,j)=>m^(1<<(a+j*d)));
         let score=0;for(const c of cs){if(cap[c]>b)throw Error('bad progression child');if(cache.has(c*24+b))score+=100;score+=b-cap[c];}
         options.push([score,a,d,cs]);
       }
       if(!options.length)throw Error('no legal proof rule');
       options.sort((x,y)=>y[0]-x[0]||x[2]-y[2]||x[1]-y[1]);
       const [,a,d,cs]=options[0];row=[m,b,d,a,...cs.map(c=>visit(c,b))];stats.progression++;stats.edges+=4;
     }
   }
   const id=ordered.length;cache.set(key,id);ordered.push(row);return id;
 }
 const roots=Array.from(requests).sort((a,b)=>a[0]-b[0]).map(([m,b])=>[m,b,visit(m,b)]);
 return {stats,roots,ordered};
}
function replayUnary(graph){
 const {roots,ordered}=graph;
 for(let i=0;i<ordered.length;i++){
   const [m,b,...rule]=ordered[i];
   if(!Number.isInteger(m)||m<0||m>=2**23||!Number.isInteger(b)||b<0)throw Error('invalid local key');
   if(!rule.length){if(Math.min(14,popcount(m))>b)throw Error('invalid population');continue;}
   const [d,a,...ids]=rule,arity=d?4:1,delta=d?0:1;
   if(ids.length!==arity||!Number.isInteger(d)||d<0||a<0||a+(arity-1)*d>=23)throw Error('invalid rule');
   for(let j=0;j<arity;j++){const id=ids[j],bit=2**(a+j*d);if(!Number.isInteger(id)||id<0||id>=i||!(m&bit)||ordered[id][0]!==m-bit||ordered[id][1]+delta!==b)throw Error('invalid dependency');}
 }
 for(const [m,b,id] of roots)if(!ordered[id]||ordered[id][0]!==m||ordered[id][1]!==b)throw Error('invalid root');
}
function encodeGraph(graph){
  const bytes=[83,70,88,49];
  function varint(value){if(!Number.isSafeInteger(value)||value<0)throw Error('bad value');while(value>=128){bytes.push((value%128)+128);value=Math.floor(value/128);}bytes.push(value);}
  function word(m){bytes.push(m&255,(m>>>8)&255,(m>>>16)&255);}
  varint(graph.ordered.length);varint(graph.roots.length);
  for(let i=0;i<graph.ordered.length;i++){
    const [m,b,...proof]=graph.ordered[i],tag=!proof.length?0:(proof[0]===0?1:2);
    word(m);bytes.push(b+32*tag);
    if(tag){const [d,a,...ids]=proof;bytes.push(tag===1?a:a+23*(d-1));for(const id of ids)varint(i-id);}
  }
  for(const [m,b,id] of graph.roots){word(m);bytes.push(b);varint(id);}
  return Uint8Array.from(bytes);
}
function decodeGraph(bytes){
  let i=0;
  function byte(){if(i>=bytes.length)throw Error('truncated certificate');return bytes[i++];}
  function varint(){let n=0,s=1;for(let j=0;j<6;j++){const b=byte();n+=(b&127)*s;if(!(b&128)){if(j&&b===0)throw Error('noncanonical integer');return n;}s*=128;}throw Error('oversized integer');}
  function word(){return byte()+256*byte()+65536*byte();}
  for(const m of [83,70,88,49])if(byte()!==m)throw Error('invalid magic');
  const n=varint(),k=varint(),ordered=[],roots=[];
  for(let idx=0;idx<n;idx++){
    const m=word(),code=byte(),b=code%32,tag=code>>>5;
    if(tag>2)throw Error('unknown node kind');
    if(tag===0){ordered.push([m,b]);continue;}
    const encoded=byte(),a=tag===1?encoded:encoded%23,d=tag===1?0:1+Math.floor(encoded/23),ids=[];
    for(let j=0;j<(tag===1?1:4);j++)ids.push(idx-varint());
    ordered.push([m,b,d,a,...ids]);
  }
  for(let j=0;j<k;j++)roots.push([word(),byte(),varint()]);
  if(i!==bytes.length)throw Error('unconsumed certificate');
  return {ordered,roots};
}
function negativeControls(graph){
 const {roots,ordered}=graph;
 const tests=[];
 function run(label,edit,undo){
   let refused=false;edit();try{replayUnary(graph);}catch{refused=true;}finally{undo();}
   if(!refused)throw Error('accepted mutation '+label);tests.push(label);
 }
 const base=ordered.find(r=>r.length===2&&r[1]>0&&Math.min(14,popcount(r[0]))===r[1]),b=base[1];
 run('understated leaf',()=>base[1]=b-1,()=>base[1]=b);
 const one=ordered.find(r=>r.length===5),ref=one[4];run('lost point deletion',()=>one[4]=ordered.length,()=>one[4]=ref);
 const split=ordered.find(r=>r.length===8),d=split[2],a=split[3],c=split[4];
 run('invalid difference',()=>split[2]=-1,()=>split[2]=d);
 run('site beyond interval',()=>split[3]=23,()=>split[3]=a);
 run('self or future child',()=>split[4]=ordered.length,()=>split[4]=c);
 const root=roots[0],old=root[2];run('mismatched root',()=>root[2]=Math.max(0,old===0?1:0),()=>root[2]=old);
 return tests;
}

const read = path=>readFileSync(new URL('local-trace/'+path,import.meta.url));
const sha = s=>createHash('sha256').update(s).digest('hex');

export function replayOriginal(rebuild=false) {
  const meta=JSON.parse(read('manifest.json'));
  const chunks=meta.parts.map(part=>{
    const raw=Buffer.from(read(part.file).toString().trim(),'base64');
    assert.equal(raw.length,part.bytes);assert.equal(sha(raw),part.sha256);return raw;
  });
  const encoded=Buffer.concat(chunks);
  assert.equal(encoded.length,meta.encoded_bytes);assert.equal(sha(encoded),meta.encoded_sha256);
  const graph=decodeGraph(encoded);
  replayUnary(graph);assert.deepEqual(negativeControls(graph),meta.negative_controls);replayUnary(graph);
  assert.equal(sha(encodeGraph(graph)),meta.encoded_sha256);
  assert.equal(sha(JSON.stringify(graph.ordered)),meta.sha256);
  assert.equal(graph.ordered.length,meta.local_nodes);assert.equal(graph.roots.length,meta.geometry.roots);
  const sparse=new Uint8Array(2**23);
  for(let m=0;m<sparse.length;m++)sparse[m]=Math.min(14,popcount(m));
  for(const [m,b] of graph.roots)sparse[m]=Math.min(sparse[m],b);
  const replay=compactRequests(meta.source,21,sparse);
  assert.deepEqual(replay.constraints,meta.constraints);
  const low=meta.source|0,high=Math.floor(meta.source/2**32);let count=0;
  physicalWords(21,w=>{if(((w|0)&low)===low&&(Math.floor(w/2**32)&high)===high)count++;});
  assert.equal(count,meta.distinct_original_inputs);
  if(rebuild){
    const exact=exactCap23(),req=compactRequests(meta.source,21,exact);
    const regenerated=unaryDAG(req.required,exact);
    assert.equal(sha(encodeGraph(regenerated)),meta.encoded_sha256);
  }
  return {support:meta.source,covered:count,global_states:replay.constraints.states,
          local_nodes:graph.ordered.length,local_roots:graph.roots.length};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(replayOriginal(process.argv[2]==='rebuild')));
