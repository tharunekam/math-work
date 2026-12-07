import {readFileSync} from 'node:fs';
const here=new URL('./',import.meta.url);
const read=x=>readFileSync(new URL(x,here),'utf8');
function ternaryParentScreen(small,medium,large){
 const inputs=[];for(const [N,rows] of Object.entries(small))for(const [id,word] of rows)inputs.push({n:+N,id,word,ordered:false});
 for(let id=0;id<medium.length;id++){const r=medium[id];inputs.push({n:r.n,id,word:r.labelled_upper_triangle,ordered:true,ratio:r.ratios_key})}
 for(let id=0;id<large.length;id++){const r=large[id];if(r.n>=14)inputs.push({n:r.n,id,word:r.lex_word,ordered:true,ratio:r.distances})}
 const add=(i,j)=>(i%3+j%3)%3+3*((Math.floor(i/3)+Math.floor(j/3))%3),neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3);
 const side=(x,y)=>{const t=add(x,neg(y));return t%3===0||Math.floor(t/3)===0?1:2};
 const out=[];
 for(const {n,id,word,ordered,ratio} of inputs){
  const w=[...word].map(Number),h=Math.max(...w)+1,edges=[];let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,w[pos++]]);
  for(let D=-1;D<h;D++){
   if(ordered&&D>=0&&D!==h-1)continue;
   const cell=Array.from({length:n},(_,i)=>i),internal=edges.filter(([, ,z])=>z===D);
   for(const [i,j] of internal){const u=cell[i],v=cell[j];for(let b=0;b<n;b++)if(cell[b]===v)cell[b]=u}
   if(edges.some(([i,j,z])=>(cell[i]===cell[j])!==(z===D)))continue;
   const names=[...new Set(cell)],sizes=names.map(i=>cell.filter(x=>x===i).length),C=names.length;
   if(C>9||Math.max(...sizes)>3||sizes.includes(3)&&sizes.filter(z=>z>1).length>1)continue;
   const kmin=Math.max(2,h-Number(D>=0)),kmax=Math.min(6,Math.floor((edges.length-internal.length-1)/n));
   if(kmin>kmax)continue;
   const classes=cell.map(x=>names.indexOf(x)),ff=Array.from({length:C},()=>Array.from({length:C},()=>new Set()));
   for(const [i,j,c] of edges)if(c!==D){ff[classes[i]][classes[j]].add(c);ff[classes[j]][classes[i]].add(c)}
   let solution=null;
   function assign(vals,used,labels){
     const b=vals.length;if(b===C){solution={vals,labels};return}
     for(const digit of b===0?[0]:b===1?[1]:[0,1,2,3,4,5,6,7,8]){
       if((used>>digit)&1)continue;const next=labels.slice();let good=true;
       for(let j=0;j<b&&good;j++){const r=side(digit,vals[j]);for(const hue of ff[b][j]){
         if(next[hue]&&next[hue]!==r){good=false;break}next[hue]=r;
       }}
       if(good){assign([...vals,digit],used|1<<digit,next);if(solution)return}
     }
   }
   assign([],0,Array(h).fill(0));
   out.push({n,id,D,kmin,kmax,sizes,canEmbed:!!solution,witness:solution,ratio});
  }
 }return out
}
const rows=ternaryParentScreen(JSON.parse(read('small-residue-palettes/small-rows.json')),JSON.parse(read('../../certificates/small-palette/public-282-embedding-frequency-replay.json')).rows,read('../../certificates/small-palette/small-physical-spectra.jsonl').trim().split('\n').map(JSON.parse));
if(rows.length!==29||rows.filter(x=>x.canEmbed).length!==1||rows.find(x=>x.canEmbed).id!==73)throw Error('unexpected terminal census');
console.log(JSON.stringify(rows,null,2));
