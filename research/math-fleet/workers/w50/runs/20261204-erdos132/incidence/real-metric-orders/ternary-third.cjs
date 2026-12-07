function ternaryUpper(k,inputs,core=false){
 const add=(i,j)=>(i%3+j%3)%3+3*((Math.floor(i/3)+Math.floor(j/3))%3),neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3);
 const side=(x,y)=>{const t=add(x,neg(y));return t%3===0||Math.floor(t/3)===0?1:2};
 const out=[];
 for(const {n,id,word,ordered,ratio} of inputs){
  const w=[...word].map(Number),h=Math.max(...w)+1,edges=[];let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,w[pos++]]);
  if(h>k+2||!core&&n<2*k+2)continue;for(let short=-1;short<h;short++)for(let D=-1;D<h;D++){
   if(short===D&&short>=0||ordered&&D>=0&&short>=D||h-Number(D>=0)-Number(short>=0)>k)continue; const inner=c=>c===short||c===D; const diam=edges.filter(e=>e[2]===D); if(new Set(diam.flatMap(e=>e.slice(0,2))).size!==2*diam.length)continue;
   if(ordered&&D>=0&&D!==h-1)continue;
   const cell=Array.from({length:n},(_,i)=>i),internal=edges.filter(([, ,z])=>inner(z));
   for(const [i,j] of internal){const u=cell[i],v=cell[j];for(let b=0;b<n;b++)if(cell[b]===v)cell[b]=u}
   if(edges.some(([i,j,z])=>(cell[i]===cell[j])!==inner(z)))continue;
   const names=[...new Set(cell)],sizes=names.map(i=>cell.filter(x=>x===i).length),C=names.length;
   if(C>9||Math.max(...sizes)>4||sizes.some((s,i)=>s===4&&diam.filter(e=>cell[e[0]]===names[i]).length!==1))continue;
   if(core){
    if(h-Number(D>=0)-Number(short>=0)!==4 || internal.length<1 || internal.length>4)continue;
   }else if(edges.length-internal.length<=k*n)continue;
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
// Pass the two upstream pattern lists and the two pinned W50 derivative files as JSON.
function runUpper(L8,L9,small,medium) {
  const inputs = [];
  for (const packet of [L8,L9]) {
    packet.patterns.forEach((word,id)=>inputs.push({n:packet.n,id,word,ordered:false}));
  }
  for(const [id,word] of small["10"]) inputs.push({n:10,id,word,ordered:false});
  medium.rows.forEach((r,id)=>inputs.push({
    n:r.n,id,word:r.labelled_upper_triangle,ordered:true,ratio:r.ratios_key
  }));
  const k3 = ternaryUpper(3,inputs);
  const k4 = ternaryUpper(4,inputs);
  const k4Nine = ternaryUpper(4,inputs.filter(x=>x.n===9),true);
  if(k3.length!==18 || k3.some(r=>r.sizes.length!==3 || !r.sizes.includes(4) || r.n<10)
      || k4.length!==0 || k4Nine.length!==2 || k4Nine.some(r=>
         r.id!==0 || r.sizes.slice().sort().join(",")!=="1,2,2,2,2"
         || !([r.short,r.D].sort((a,b)=>a-b).join(",")==="-1,1"))) {
    throw new Error("Unexpected ternary third-grade census");
  }
  return {inputCounts:Object.fromEntries([...new Set(inputs.map(x=>x.n))].map(n=>
    [n,inputs.filter(x=>x.n===n).length])),k3,k4,k4Nine};
}

if(typeof require!=="undefined" && require.main===module){
  const inputs=process.argv.slice(2);
  if(inputs.length!==4) throw new Error("usage: node ternary-third.cjs L8.json L9.json small-rows.json public-282-embedding-frequency-replay.json");
  const fs=require("node:fs");
  const json=inputs.map(p=>JSON.parse(fs.readFileSync(p,"utf8")));
  process.stdout.write(JSON.stringify(runUpper(...json), null, 2)+"\n");
}

if(typeof module!=="undefined")module.exports={ternaryUpper,runUpper};
