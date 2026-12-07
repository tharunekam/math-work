function coreCheck(k,inputs){
 const add=(i,j)=>(i%3+j%3)%3+3*((Math.floor(i/3)+Math.floor(j/3))%3),neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3);
 const side=(x,y)=>{const t=add(x,neg(y));return t%3===0||Math.floor(t/3)===0?1:2};
 const out=[];
 for(const {n,id,word,ordered,ratio} of inputs){
  const w=[...word].map(Number),h=Math.max(...w)+1,edges=[];let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,w[pos++]]);
  if(h>k+2)continue;for(let short=-1;short<h;short++)for(let D=-1;D<h;D++){
   if(short===D&&short>=0||ordered&&D>=0&&short>=D||h-Number(D>=0)-Number(short>=0)>k)continue; const inner=c=>c===short||c===D; const diam=edges.filter(e=>e[2]===D); if(new Set(diam.flatMap(e=>e.slice(0,2))).size!==2*diam.length)continue;
   if(ordered&&D>=0&&D!==h-1)continue;
   const cell=Array.from({length:n},(_,i)=>i),internal=edges.filter(([, ,z])=>inner(z));
   for(const [i,j] of internal){const u=cell[i],v=cell[j];for(let b=0;b<n;b++)if(cell[b]===v)cell[b]=u}
   if(edges.some(([i,j,z])=>(cell[i]===cell[j])!==inner(z)))continue;
   const names=[...new Set(cell)],sizes=names.map(i=>cell.filter(x=>x===i).length),C=names.length;
   if(C>9||Math.max(...sizes)>4||sizes.some((s,i)=>s===4&&diam.filter(e=>cell[e[0]]===names[i]).length!==1))continue;
   if(internal.length===0||D<0&&short<0)continue;
   const classes=cell.map(x=>names.indexOf(x)),ff=Array.from({length:C},()=>Array.from({length:C},()=>new Set()));
   for(const [i,j,c] of edges)if(!inner(c)){ff[classes[i]][classes[j]].add(c);ff[classes[j]][classes[i]].add(c)}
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
   if(solution)out.push({n,id,short,D,sizes,witness:solution,ratio});
  }
 }return out
}
const fs=require("node:fs"),rows=fs.readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/).map(JSON.parse).filter(x=>x.n>=14);
const inputs=rows.map((x,id)=>({n:x.n,id,word:x.lex_word,ordered:x.family==="triangular"}));
const out=coreCheck(6,inputs).filter(r=>r.short<0||r.D<0);
if(inputs.length!==102||out.length!==0)throw Error("unexpected single-inner-hue core");
console.log(JSON.stringify({fourteenThroughSixteen:inputs.length,singleInner:out.length}));
