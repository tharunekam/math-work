import {readFile} from 'node:fs/promises';

// Independent pointwise Rule 30 implementation; every exterior bit is free.
function independentFour(K,table,M){const S=2**K,stepA=Array.from({length:4},()=>new Uint32Array(S)),bits=Array(K);for(let word=0;word<S;word++){for(let j=0;j<K;j++)bits[j]=Math.floor(word/2**j)%2;for(let e=0;e<2;e++)for(let c=0;c<2;c++){let out=0;for(let j=0;j<K;j++){const l=j?bits[j-1]:c,r=j+1<K?bits[j+1]:e;out+=2**j*(l^Number(Boolean(bits[j]||r)))}stepA[2*c+e][word]=out}}
 const masks=new Uint32Array(S);let gen=0,visits=0;function image(rows,drive){const left=stepA[2*drive],right=stepA[2*drive+1],out=[];gen++;visits+=2*rows.length;for(const x of rows){const a=left[x],b=right[x];if(masks[a]!==gen){out.push(a);masks[a]=gen}if(masks[b]!==gen){out.push(b);masks[b]=gen}}return out}
 let base=Array.from({length:S},(_,i)=>i),stages=[];const triples=[];for(const row of table.small)for(const[b,A]of row.pairs)for(let a=0;a<A;a++)triples.push([a,b,row.gap]);const need=new Set(triples.map(gs=>M-gs.reduce((a,g)=>a+g,3)));for(let d=0;d<=Math.max(...need);d++){if(need.has(d))stages[d]=base;base=image(base,1)}let hash=2166136261,zeros=0,ones=0;const exceptions=[];for(const [a,b,c] of triples){const d=M-(a+b+c+3);let states=stages[d];for(const g of [a,b,c]){states=image(states,0);for(let j=0;j<g;j++)states=image(states,1)}let classes=0;for(const x of states)classes|=1<<(x%2);if(classes===3){exceptions.push([d,a,b,c]);continue}if(classes===1)zeros++;else if(classes===2)ones++;else throw Error("Empty");for(const v of [d,a,b,c,classes,states.length])hash=Math.imul(hash^v,16777619)>>>0}return{width:K,putative_bound:M,templates:triples.length,initial_cases:[Math.min(...need),Math.max(...need)],point_rule_checks:4*S*K,checked_successors:visits,zeros,ones,exceptions,fnv32:hash.toString(16).padStart(8,"0")}}

const plan=JSON.parse(await readFile(new URL("strip-template-plan.json",import.meta.url),"utf8"));
const expected=JSON.parse(await readFile(new URL("four-white-strip.json",import.meta.url),"utf8")).independent;
const actual=independentFour(18,plan.thresholds,81);
if(JSON.stringify(actual)!==JSON.stringify(expected)) throw Error("Four-white numerical certificate mismatch");
console.log(JSON.stringify(actual));
