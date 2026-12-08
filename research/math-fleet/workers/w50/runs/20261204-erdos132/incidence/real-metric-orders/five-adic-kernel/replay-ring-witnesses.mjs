import {readFileSync} from 'node:fs';
import {build} from '../twenty-five-norm-phase/seventeen-digit-lifts.mjs';
const points=Array.from({length:625},(_,i)=>i);
function generate(){
function greedy(palette,tab){
 const allowed=new Set(palette),v=points.filter(x=>allowed.has(tab[x][0])&&allowed.has(tab[x][1])),left=new Set(v),colors=Array(625).fill(0);
 let k=0;while(left.size){const independent=[];
  for(const x of [...left])if(independent.every(y=>!allowed.has(tab[x][y]))){independent.push(x);left.delete(x);colors[x]=k;}
  k++;
 }
 let packed=0n;for(let i=624;i>=0;i--)packed=16n*packed+BigInt(colors[i]);
 if(k>16)throw Error('too many colors '+k);
 for(const i of v)for(const j of v)if(allowed.has(tab[i][j])&&colors[i]===colors[j])throw Error('invalid coloring');
 return {mask:palette.reduce((a,x)=>a+(1<<x),0),packed:packed.toString(16),k,size:v.length};
}
const rows=[];const tab=build('ring');
for(const budget of [[0,1,2,3,1],[0,1,3,2,1]]) {
 const opts=[[],[[1]]];for(let h=2;h<=4;h++){const l=[];for(let m=1;m<32;m++){const v=[0,1,2,3,4].filter(i=>m&(1<<i)).map(i=>h+5*i);if(v.length===budget[h])l.push(v);}opts[h]=l;}
 for(const b of opts[2])for(const c of opts[3])for(const d of opts[4])rows.push(greedy([1,...b,...c,...d],tab));
}return rows;
}
const witnesses=generate();
for(let i=0;i<40;i++){
 const page='BankColorPage'+String(i).padStart(2,'0')+'.lean';
 const source=readFileSync(new URL(page,import.meta.url),'utf8');
 const found=[...source.matchAll(/⟨(\d+), 0x([0-9a-f]+)⟩/g)];
 if(found.length!==25)throw Error('incomplete '+page);
 for(let j=0;j<25;j++){const r=witnesses[25*i+j];if(Number(found[j][1])!==r.mask||found[j][2]!==r.packed)throw Error('wrong '+page+' coloring '+j);}
}
console.log(JSON.stringify({palettes:witnesses.length,minimumColors:Math.min(...witnesses.map(x=>x.k)),maximumColors:Math.max(...witnesses.map(x=>x.k))}));
