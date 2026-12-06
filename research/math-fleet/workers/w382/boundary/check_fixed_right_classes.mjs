/** Propagate any crossing whose right-hand positions occur in every word
 * of the physical class. Each remaining crossing still acts on its exact columns. */
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';

function anchoredSearch(words,demand,small,long,rank,twentyOnly=false){
 const all=(1n<<BigInt(words.length))-1n,cols=[];
 for(let j=0;j<45;j++){let chunks=new Uint32Array(Math.ceil(words.length/32));for(let i=0;i<words.length;i++)if(Math.floor(words[i]/2**j)%2)chunks[i>>>5]|=1<<(i%32);cols[j]=BigInt('0x'+Array.from(chunks,x=>x.toString(16).padStart(8,'0')).reverse().join(''));}
 const fixed=cols.reduce((v,col,i)=>v+(col===all?2**i:0),0);
 const local=Array.from({length:45},()=>[]),cuts=Array.from({length:45},()=>[]);
 let initial=0n,seeded=0,constant=0;
 for(let d=1;3*d<90;d++)for(let a=0;a<45&&a+3*d<90;a++){
   const l=[],r=[];
   for(let i=0;i<4;i++){const p=a+i*d;if(p<45)l.push(p);else r.push(p-45);}
   let blocked=all;for(const p of r)blocked&=cols[p];if(!blocked)continue;
   if(blocked===all){if(r.length){seeded++;if(l.length===1)constant++;}
     if(l.length===1){initial|=1n<<BigInt(l[0]);continue;}
     const rest=l.slice(2).reduce((s,p)=>s+2**p,0);
     local[l[1]].push([rest|0,Math.floor(rest/2**32),1n<<BigInt(l[0])]);continue;
   }
   const mask=l.reduce((s,p)=>s+2**p,0);cuts[a].push([mask|0,Math.floor(mask/2**32),blocked]);
 }
 const limits=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n),checked=new Map(),stats={nodes:0,lookup:0,lookup_fallback:0,rank_closed:0,column_closed:0};
 function cap(w,n){
   if(twentyOnly){
     const start=n%20||20;
     const part=(offset,length)=>{let total=0;while(length){const take=Math.min(20,length);total+=small[Math.floor(w/2**offset)%2**take];offset+=take;length-=take;}return total;};
     return n<=20?small[w]:Math.min(part(0,n),small[w%2**start]+part(start,n-start));
   }
   if(w<2**20)return small[w];stats.lookup++;
   const saved=long.get(w);
   if(saved!==undefined)return saved;
   stats.lookup_fallback++;if(checked.has(w))return checked.get(w);
   const best=[0];
   const tails=Array.from({length:n},(_,i)=>Math.floor(w/2**i));
   for(let r=1;r<=n;r++){let k=rank[r];for(let width=1;width<=Math.min(r,20);width++)k=Math.min(k,best[r-width]+small[(tails[r-width]|0)&((1<<width)-1)]);best[r]=k;}
   checked.set(w,best[n]);return best[n];
 }
 function walk(n,w,ban,k,cs){
   stats.nodes++;if(!cs){stats.column_closed++;return;}
   if(!k)throw Error('a twenty-point half survives: '+w+' / '+words[(cs&-cs).toString(2).length-1]);
   const avail=Number(limits[n]&~ban);
   if(cap(avail,n)<k){stats.rank_closed++;return;}
   const j=n-1;walk(j,w,ban,k,cs);
   if((ban>>BigInt(j))&1n)return;
   const nw=w+2**j,lo=nw|0,hi=Math.floor(nw/2**32);let c=cs,b=ban;
   for(const [l,h,v] of cuts[j])if((lo&l)===l&&(hi&h)===h){c&=~v;if(!c)break;}
   if(c)for(const [l,h,v] of local[j])if((lo&l)===l&&(hi&h)===h)b|=v;
   walk(j,nw,b,k-1,c);
 }
 walk(45,0,initial,demand,all);
 return {words:words.length,demand,fixed,fixed_rows:seeded,root_units:constant,initial_banned:Number(initial),remaining_column_rows:cuts.reduce((a,x)=>a+x.length,0),...stats,extra_tiling_masks:checked.size};
}

export {anchoredSearch};

if(process.argv[1]===fileURLToPath(import.meta.url)){
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8');
const summary=JSON.parse(read('matrix/fixed-right-classes.json'));
const ranks=JSON.parse(read('../census/maxima-through-45.json')).caps;
const source=JSON.parse(read('matrix/rank20-central-classes.json')).classes;
const groups=new Map(source.map(r=>[r.key,[]]));
physicalWords(21,w=>groups.get(w%4096)?.push(w));
const small=exactCap23().subarray(0,2**20);
const long=new Map(read('matrix/long-capacities.tsv').trim().split('\n').map(l=>l.split('\t').map(Number)));
for(const entry of source){
  const words=groups.get(entry.key);
  assert.equal(words.length,entry.words);
  const result={key:entry.key,previous:entry.nodes,...anchoredSearch(words,20,small,long,ranks)};
  assert.deepEqual(result,summary.classes.find(r=>r.key===entry.key));
  if(entry.key===1461){
    const onlyTwenty=anchoredSearch(words,20,small,long,ranks,true);
    assert.deepEqual(onlyTwenty,JSON.parse(read('matrix/fixed-right-class1461-twenty.json')));
  }
  console.log(JSON.stringify(result));
}
}
