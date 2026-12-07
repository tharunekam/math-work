import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function enumerateHalf23(){
 function pop(w){w-=w>>>1&0x55555555;w=(w&0x33333333)+(w>>>2&0x33333333);return (((w+(w>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
 function layer(n){const good=new Uint8Array(2**n),by=Array.from({length:n+1},()=>[]);good[0]=1;
 for(let i=0;i<n;i++){const b=2**i,last=[];for(let d=1;3*d<=i;d++)last.push(2**(i-d)|2**(i-2*d)|2**(i-3*d));for(let t=0;t<b;t++){if(!good[t]||last.some(z=>(z&t)===z))continue;const w=b+t;good[w]=1;const k=pop(w);if(k>=9)by[k].push(w)}}return {good,by}}
 const parts=[layer(23),layer(22)],edges=[];
 for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){const p=[0,0];for(let i=0;i<4;i++){const n=a+i*d;p[n%2]|=1<<(n>>1)}edges.push(p)}
 const full=[],splits=[];
 for(let a=9;a<=14;a++){const b=23-a;if(!parts[0].by[a]?.length||!parts[1].by[b]?.length)continue;const flip=parts[0].by[a].length>parts[1].by[b].length?1:0;const src=flip?b:a,n=flip?23:22,count=flip?a:b;let hits=0;
 for(const fixed of parts[flip].by[src]){
  const avoid=new Int32Array(n);for(const e of edges)if((fixed&e[flip])===e[flip]){const pair=e[1-flip],u=pair&-pair,v=pair-u;avoid[31-Math.clz32(u)]|=v;avoid[31-Math.clz32(v)]|=u}
  function visit(t,w,k){if(!k){const h=flip?[t,fixed]:[fixed,t];let word=0;for(let i=0;i<45;i++)if((h[i%2]>>(i>>1))&1)word+=2**i;full.push(word);hits++;return}
  while(pop(w)>=k){const low=w&-w;w-=low;const nt=t|low;if(parts[1-flip].good[nt])visit(nt,w&~avoid[31-Math.clz32(low)],k-1)}}
  visit(0,2**n-1,count);
 }splits.push([a,b,hits])}
 full.sort((a,b)=>a-b);if(full.length!==2892||new Set(full).size!==2892)throw Error('Catalogue mismatch');return{full,splits};
}
const source=readFileSync(new URL('../reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.R1.lean',import.meta.url),'utf8');
const data=source.split('def catalogue : List Nat :=')[1].split('def H1 : Prop')[0];
const listed=[...data.matchAll(/\d+/g)].map(x=>Number(x[0]));
const actual=enumerateHalf23();assert.deepEqual(actual.full,listed);assert.deepEqual(actual.splits.map(x=>x[2]),[106,866,1466,432,22]);
console.log('Reproduced all 2892 listed physical masks.');
