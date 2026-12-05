import {readFileSync, writeFileSync} from 'node:fs';
import {twoFixedEdges,realizeAxis} from '../n51-diagonal/two_fixed_boundary_projections.mjs';

const [file, inventoryFile, dest, wantedText='500', limitText='20000']=process.argv.slice(2);
const wanted=Number(wantedText), limit=Number(limitText);
const {side,labels}=JSON.parse(readFileSync(inventoryFile,'utf8'));
const rows=readFileSync(file,'utf8').split('\n').filter(s=>s.startsWith('retain ')).map(s=>{
  const [,m,f]=s.split(' ');
  const used=BigInt('0x'+m), turned=BigInt('0x'+f);
  const rectangles=labels.flatMap((k,i)=>{
    const flag=1n<<BigInt(i);
    if(!(used&flag))return [];
    const w=k+Number(Boolean(turned&flag));
    return [[k,w,2*k+1-w]];
  });
  return {used, rectangles, m, f};
});
rows.sort((a,b)=>b.rectangles.length-a.rectangles.length || a.m.localeCompare(b.m) || a.f.localeCompare(b.f));
const stats={input_rows:rows.length,target_pairs:wanted,node_limit:limit,tested:0,excluded:0,partial:0,nodes:0,completed_axes:0,witnesses:[],pairs:[]};
outer:for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  const bottom=rows[i],top=rows[j];
  if((bottom.used&top.used)!==0n||labels.length-bottom.rectangles.length-top.rectangles.length>30)continue;
  const ans=twoFixedEdges(side,labels,bottom.rectangles,top.rectangles,limit,realizeAxis);
  stats.tested++; stats.nodes+=ans.nodes;stats.completed_axes+=ans.axisCompletions;
  stats.pairs.push([bottom.m,bottom.f,top.m,top.f,ans.status,ans.nodes]);
  if(ans.status==='excluded')stats.excluded++;
  if(ans.status==='partial')stats.partial++;
  if(ans.status==='witness'){stats.witnesses.push(ans.solution);break outer;}
  if(stats.tested===wanted)break outer;
}
writeFileSync(dest,JSON.stringify(stats)+'\n');
console.log(JSON.stringify({...stats,pairs:undefined}));
