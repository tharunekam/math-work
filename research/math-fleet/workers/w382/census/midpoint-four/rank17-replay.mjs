export function enumerateRank(n,k){
 const bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(n))-1n;
 const table=new Uint8Array(1<<16);for(let j=1;j<table.length;j++)table[j]=table[j>>1]+(j&1);
 function pop(w){return table[Number(w&65535n)]+table[Number((w>>16n)&65535n)]+table[Number(w>>32n)]}
 const incident=Array.from({length:n},()=>[]);
 for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++){const r=[a,a+d,a+2*d,a+3*d];for(const j of r){const rest=r.filter(x=>x!==j);for(const m of rest){const pair=rest.filter(x=>x!==m);incident[j].push([bit[pair[0]]|bit[pair[1]],bit[m]])}}}
 const words=[];let nodes=0;
 function visit(w,live,needed){nodes++;if(!needed){words.push(Number(w));return}
   while(pop(live)>=needed){const one=live&-live;live^=one;const index=one>0xffffffffn?32+31-Math.clz32(Number(one>>32n)):31-Math.clz32(Number(one));let next=live;for(const [pair,last]of incident[index])if((pair&w)===pair)next&=~last;visit(w|one,next,needed-1)}
 }
 visit(0n,full,k);words.sort((a,b)=>a-b);return {words,nodes};
}
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {fileURLToPath} from "node:url";
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const expected = JSON.parse(readFileSync(new URL("./rank-17.json",import.meta.url),"utf8"));
  const result = enumerateRank(33,17);
  assert.equal(result.nodes,expected.search_nodes);
  assert.deepEqual(result.words,expected.words);
  const previous = JSON.parse(readFileSync(new URL("../midpoint-three/lean/catalogues.json",import.meta.url),"utf8"));
  const faces = new Set();
  for(const word of previous.suffix18) {
    const w=BigInt(word);
    for(let bits=w;bits;bits&=bits-1n) faces.add(Number(w^(bits&-bits)));
  }
  const rank17 = new Set(result.words);
  assert.ok([...faces].every(w=>rank17.has(w)));
  assert.equal(faces.size,expected.extends_to_eighteen);
  console.log(JSON.stringify({rank17:rank17.size,extends:faces.size,maximal:rank17.size-faces.size,nodes:result.nodes}));
}
