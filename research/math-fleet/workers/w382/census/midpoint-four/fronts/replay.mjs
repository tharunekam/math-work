import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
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
function clean(w,n){for(let d=1n;3n*d<BigInt(n);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true}
function population(w){let n=0;for(;w;w&=w-1n)n++;return n}
const witnesses=read('FrontReachability.lean').match(/private def witnesses : Array Nat := #\[([\s\S]+?)\]/)[1].split(',').map(x=>BigInt(x.trim()));
assert.equal(witnesses.length,4096);
const exceptions=[3140,3208,3588,3712],ns=[];
for(let j=0;j<4096;j++){
 const p=BigInt(j),v=witnesses[j];if(clean(p,12)&&population(p)===4){ns.push(j);assert.equal(v===0n,exceptions.includes(j));if(v){assert.equal(v&4095n,p);assert.equal(population(v),21);assert.equal(clean(v,45),true)}}else assert.equal(v,0n);
}
assert.equal(ns.length,477);
for(const [i,w] of [[3140,"30176635063364"],[3208,"16294478023816"],[3588,"31800400678404"],[3712,"31804263960192"]]){const v=BigInt(w);assert.equal(population(v),20);assert.equal(clean(v,45),true);assert.equal(Number(v&4095n),i)}
const out=[];
for(const p of [...exceptions,3600]){
 const cs=read('FrontCase'+p+'.lean').match(/^private def tree : Cert := (.+)$/m)[1];
 const s=physicalReplay([[p,cs]],45,21,x=>x,x=>4095n^x,p===3600?[25163609894416]:[]);
 out.push([p,s]);
}
console.log(JSON.stringify({positive:473,capacity20:4,roots:out}));
