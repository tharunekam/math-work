import {readFileSync,readdirSync} from 'node:fs';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';

function physicalReplay(entries,n,threshold,seed,banned,targets){
 const allowed=new Set(targets.map(String)),hits=new Set(),full=(1n<<BigInt(n))-1n,stats={nodes:0,caps:0,forks:0,hits:0,groups:0};
 function clean(w){for(let d=1n;3n*d<BigInt(n);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true}
 function pop(w){let i=0;while(w){w&=w-1n;i++}return i}
 function ok(c,m){if(!c)throw Error(m)}
 for(const [word,term]of entries){
   const ts=term.match(/\.\w+|\d+|[\[\](),]/g);let i=0;
   function eat(x){ok(ts[i++]===x,'invalid encoding')}
   function visit(on,off){
     stats.nodes++;eat('(');const op=ts[i++],val=BigInt(ts[i++]);
     if(op==='.fork'){stats.forks++;ok(val<BigInt(n),'split outside');const b=1n<<val;visit(on,off|b);visit(on|b,off)}
     else if(op==='.hit'){stats.hits++;ok(allowed.has(String(val))&&(val&on)===val,'unsigned target');hits.add(String(val))}
     else {stats.caps++;ok(op==='.cap'&&val<=full,'cap mask');let used=0n,k=0;eat('[');
       while(ts[i]!==']'){eat('[');let g=0n;for(;;){const j=BigInt(ts[i++]),b=1n<<j;ok(j<BigInt(n)&&!(g&b),'bad group element');g|=b;if(ts[i]!==',')break;i++}eat(']');ok(g&&(g&val)===g&&!(g&used)&&!clean(on|g),'invalid disjoint obstruction');used|=g;stats.groups++;k++;if(ts[i]===',')i++}
       eat(']');ok(pop(val)-k<threshold,'leaf exceeds capacity');
       for(let x=full&~(val|off);x;x&=x-1n)ok(!clean(on|(x&-x)),'unjustified exclusion');
     }eat(')')
   }
   visit(seed(BigInt(word)),banned(BigInt(word)));ok(i===ts.length,'trailing input');
 }ok(hits.size===allowed.size,'not all attainable targets occurred');return stats;
}
function read(path){return readFileSync(new URL(path,import.meta.url),'utf8')}
const right=JSON.parse(read('../rank22-opposite-capacities.json')).rows.map(r=>r.right);
const winners=JSON.parse(read('../forties.json')).rank22;
const suffix=JSON.parse(read('../../midpoint-three/lean/catalogues.json')).suffix18;
function extract(regex,domain){
  const entries=[];
  for(const n of readdirSync(fileURLToPath(new URL('.',import.meta.url))).sort().filter(p=>regex.test(p))){
    for(const m of read(n).matchAll(/^private def tree(\d+) : Cert := (.+)$/gm))entries.push([Number(m[1]),m[2]]);
  }
  assert.deepEqual(entries.map(x=>x[0]).sort((a,b)=>a-b),[...domain].sort((a,b)=>a-b));
  return entries;
}
const expands=physicalReplay(extract(/^ExpandTo22\d+\.lean$/,suffix),45,22,w=>w<<12n,()=>0n,right);
const boards=physicalReplay(extract(/^BoardWith22\d+\.lean$/,right),90,40,w=>w<<45n,w=>(((1n<<45n)-1n)^w)<<45n,winners);
const expected=JSON.parse(read('../forties.json')).summary.native_certificates;
assert.deepEqual(expands,expected.extensions);
assert.deepEqual(boards,expected.boards);
const base=read('FourRankBase.lean');
const embedded=[...base.matchAll(/^def right\d+ : List Nat := \[([\d, ]+)\]$/gm)].flatMap(m=>m[1].split(',').map(Number));
assert.deepEqual(embedded,right);
for(const word of right){
  const w=BigInt(word);let n=0;
  for(let i=12;i<45;i++){
    const m=w|(1n<<BigInt(i));let clean=true;
    for(let d=1n;3n*d<45n;d++)if(m&(m>>d)&(m>>(2n*d))&(m>>(3n*d))){clean=false;break}
    n+=Number(clean);
  }
  assert.ok(n<=18);
}
console.log(JSON.stringify({right_halves:right.length,attaining_boards:winners.length,expands,boards}));
