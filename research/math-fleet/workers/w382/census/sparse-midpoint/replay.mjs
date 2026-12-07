import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
const here=dirname(fileURLToPath(import.meta.url));
function classifyDense33(){
 const n=33,threshold=19,full=(1n<<33n)-1n;
 const table=new Uint8Array(1<<16);for(let m=1;m<table.length;m++)table[m]=table[m>>1]+(m&1);
 const pop=w=>table[Number(w&65535n)]+table[Number((w>>16n)&65535n)]+Number(w>>32n);
 const bits=Array.from({length:33},(_,i)=>1n<<BigInt(i));
 const words=[7350354871,7365648823,7969628599,7970144695,7970144731,7977791707].map(BigInt);
 const aps=[];for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++)aps.push({a,d,mask:[0,1,2,3].reduce((v,k)=>v|bits[a+k*d],0n)});
 const stats={nodes:0,leaves:0,catalogue:0,budget:0,splits:0,max_depth:0};
 function classify(on,off,depth){
  stats.nodes++;if(stats.nodes>400000)throw Error('node limit');stats.max_depth=Math.max(stats.max_depth,depth);
  for(let k=0;k<words.length;k++)if((on&words[k])===words[k]){stats.leaves++;stats.catalogue++;return {found:k}}
  let live=full^off;
  for(const edge of aps){if(edge.mask&off)continue;const remaining=edge.mask&~on;
   if(!remaining)throw Error('inconsistent chosen state');
   if(!(remaining&(remaining-1n)))live&=~remaining;
  }
  if((on&live)!==on)throw Error('inconsistent support');
  let optional=live&~on;
  if(pop(live)<threshold){stats.budget++;stats.leaves++;return {groups:[]}}
  const available=bits.map((bit,i)=>({i,bit})).filter(e=>optional&e.bit);
  const near=new Array(n).fill(0n),influence=new Int32Array(n),bigger=[];
  for(const e of aps){if((e.mask&live)!==e.mask)continue;const resid=e.mask&~on,sz=pop(resid);
   if(sz<2)throw Error('singleton propagation');
   for(let k=0;k<4;k++){const v=e.a+k*e.d;if(resid&bits[v]){
      influence[v]+=sz===2?15:sz===3?4:1;
      if(sz===2)near[v]|=(resid^bits[v]);}}
   if(sz>2)bigger.push(resid);
  }
  function pack(order){
   let pool=optional,drop=0;const groups=[];
   for(const {i,bit}of order){if(!(pool&bit))continue;let g=bit,candidates=near[i]&pool;
    for(const other of order)if(other.bit&candidates){g|=other.bit;break;}
    if(g!==bit){groups.push({clique:Number(g)});pool&=~g;drop+=pop(g)-1}
   }
   for(const g of bigger){if((pool&g)===g){groups.push({edge:Number(g)});pool&=~g;drop++;}}
   return {groups,drop};
  }
  const descending=available.slice().sort((a,b)=>pop(near[b.i])-pop(near[a.i])||influence[b.i]-influence[a.i]||a.i-b.i);
  for(const order of [descending,descending.slice().reverse(),available]){
   const p=pack(order);if(pop(live)-p.drop<threshold){stats.budget++;stats.leaves++;return {groups:p.groups}}
  }
  const first=available.slice().sort((a,b)=>influence[b.i]-influence[a.i]||Math.abs(a.i-16)-Math.abs(b.i-16)||a.i-b.i)[0];
  if(!first)throw Error('unknown large word: '+on);
  const cutoff=full^live,at=first.bit;stats.splits++;
  return {site:first.i,no:classify(on,cutoff|at,depth+1),yes:classify(on|at,cutoff,depth+1)};
 }
 const root=classify(0n,0n,0);return {width:n,threshold,words:words.map(Number),stats,root};
}

function encodeDense33(tree) {
 const n=33,full=(1n<<33n)-1n, pop=w=>w.toString(2).split('1').length-1;
 const bits=Array.from({length:n},(_,j)=>1n<<BigInt(j)), aps=[];
 for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++)aps.push([0,1,2,3].reduce((w,k)=>w|bits[a+k*d],0n));
 const valid=w=>!aps.some(m=>(w&m)===m);
 let leaves=0,branches=0,groups=0,choices=0;
 function emit(node,on,off) {
  if(node.found!==undefined){const w=BigInt(tree.words[node.found]);if((w&on)!==w)throw Error('wrong catalogue');leaves++;return '(.hit '+w+')'}
  if(node.site!==undefined){const j=node.site,bit=bits[j];if((on&bit)||(off&bit)||!valid(on|bit))throw Error('wrong split');branches++;return '(.fork '+j+' '+emit(node.no,on,off|bit)+' '+emit(node.yes,on|bit,off)+')'}
  let possible=0n;for(let j=0;j<n;j++)if(!(bits[j]&off)&&valid(on|bits[j]))possible|=bits[j];
  let used=0n,ways=1;const rows=[];
  for(const g of node.groups){const w=BigInt(g.clique??g.edge),xs=bits.map((b,i)=>w&b?i:-1).filter(i=>i!==-1);
   if((w&~possible)||(w&on)||(w&used)||valid(on|w)||xs.length<2)throw Error('invalid disjoint row');used|=w;ways*=xs.length;rows.push('['+xs.join(',')+']')}
  if(pop(possible)-rows.length>=tree.threshold)throw Error('inadequate capacity');
  leaves++;groups+=rows.length;choices+=ways;
  return '(.cap '+possible+' ['+rows.join(',')+'])';
 }
 const parts=[];
 function collect(node,on,off,depth){if(depth===5||node.site===undefined){const key=parts.length;parts.push({key,on:String(on),off:bits.map((b,i)=>b&off?i:-1).filter(i=>i!==-1),term:emit(node,on,off)});return {part:key}}const b=bits[node.site];return {site:node.site,no:collect(node.no,on,off|b,depth+1),yes:collect(node.yes,on|b,off,depth+1)}}
 const head=collect(tree.root,0n,0n,0);return {head,parts,leaves,branches,groups,choices};
}

function crossedBudget(word) {
  const n=90,limit=38;
  const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
  const full=(1n<<BigInt(n))-1n;
  const edges=[];
  for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++){const sites=[a,a+d,a+2*d,a+3*d];edges.push({sites,mask:sites.reduce((m,j)=>m|bits[j],0n)})}
  const selected=BigInt(word)<<45n;
  function pop(w){let p=0;while(w){p++;w&=w-1n}return p}
  function list(w){return bits.map((b,i)=>(b&w)?i:-1).filter(i=>i>=0)}
  function free(w){return edges.every(e=>(e.mask&w)!==e.mask)}
  const st={nodes:0,leaves:0,groups:0,maxDepth:0,choices:0};
  function rec(w,off,depth){
    st.nodes++;if(st.nodes>15000)throw Error('node bound');st.maxDepth=Math.max(st.maxDepth,depth);
    let live=full&~off;
    for(const e of edges){const missing=e.mask&~w;if(!missing)throw Error('known 4AP');if(!(missing&(missing-1n)))live&=~missing}
    const rest=live&~w;
    const remaining=edges.filter(e=>(e.mask&live)===e.mask).map(e=>e.mask&~w);
    const frequency=Array(n).fill(0);for(const g of remaining){const m=pop(g);if(m<2)throw Error('bad residual');for(const i of list(g))frequency[i]+=m===2?19:m===3?4:1}
    const groups=remaining.sort((a,b)=>pop(a)-pop(b));
    const optional=list(rest);
    const orders=[groups,[...groups].sort((a,b)=>pop(a)-pop(b)||list(a).reduce((t,i)=>t+frequency[i],0)-list(b).reduce((t,i)=>t+frequency[i],0))];
    for(const order of orders){let used=0n;const pack=[];for(const g of order){if(!(g&used)){used|=g;pack.push(g)}if(pop(live)-pack.length<=limit)break}
      if(pop(live)-pack.length<=limit){st.leaves++;st.groups+=pack.length;st.choices+=pack.reduce((p,g)=>p*pop(g),1);
        for(const i of list(full&~(off|live)))if(free(w|bits[i]))throw Error('unjustified cut');
        let seen=0n;for(const g of pack){if(seen&g||free(w|g))throw Error('unjustified group');seen|=g}
        return '(.cap '+live+' ['+pack.map(g=>'['+list(g).join(',')+']').join(',')+'])';
      }}
    const i=optional.sort((a,b)=>frequency[b]-frequency[a]||a-b)[0];if(i===undefined)throw Error('39-set exists');
    return '(.fork '+i+' '+rec(w,off|bits[i],depth+1)+' '+rec(w|bits[i],off,depth+1)+')';
  }
  const term=rec(selected,0n,0);return {word,selected:String(selected),st,term}
}

const catalogue=classifyDense33();
const encoded=encodeDense33(catalogue);
for(const p of encoded.parts){
 const fname='Sparse33Part'+String(p.key).padStart(2,'0')+'.lean';
 assert.ok(readFileSync(join(here,fname),'utf8').includes(p.term),fname);
}
const expected=JSON.parse(readFileSync(join(here,'geometry.json'),'utf8'));
assert.deepEqual(catalogue.stats,expected.catalogue_certificate);
assert.deepEqual(catalogue.words,expected.suffix_words);
function isFree(w,n) {
 for(let d=1n;3n*d<BigInt(n);d++){
  if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;
 }
 return true;
}
function pop(w){let k=0;while(w){k++;w&=w-1n}return k}
for(const [i,test] of expected.crossing_certificates.entries()){
 const r=crossedBudget(test.word);
 assert.deepEqual(r.st,test.statistics);
 const fragments=(r.term.match(/\(\.cap [0-9]+ \[[^)]*\]\)/g)||[]).sort();
 const actual=[];
 for(let j=0;j<test.parts;j++){
  const name='SparseCrossPart'+i+String(j).padStart(2,'0')+'.lean';
  const source=readFileSync(join(here,name),'utf8');
  actual.push(...(source.match(/\(\.cap [0-9]+ \[[^)]*\]\)/g)||[]));
 }
 assert.deepEqual(actual.sort(),fragments);
 const board=BigInt(test.sharp_witness);
 assert.equal(board>>45n,BigInt(test.word));
 assert.ok(isFree(board,90));
 assert.equal(pop(board),38);
 assert.equal(pop((board>>45n)&4095n),2);
}
console.log('Replayed 9,739 catalogue nodes, both crossing trees, and both 38-site witnesses.');
