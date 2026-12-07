// Reconstruct each exact physical edge table and compare to the committed native Lean source.
import fs from 'node:fs';
import {createHash} from 'node:crypto';
const chartURL=new URL('./chart.mjs',import.meta.url);
let outer=fs.readFileSync(chartURL,'utf8');
const bytes=Buffer.from(outer);
if(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex')!=='85454a8c97b02a6166fabe3d32d0f368595d0002')throw Error('unexpected physical chart producer');
outer=outer.replaceAll('import.meta.url',JSON.stringify(chartURL.href));
const injections=[
 ['function scanAnchoredCliques(M, complexRows, realRows, cyclotomic, certifyRealOrder) {',
  'function scanAnchoredCliques(M, complexRows, realRows, cyclotomic, certifyRealOrder) {\n const decks=[];'],
 ['    search([0, 1, anchor], cand, counts)',
  '    const verts=[0,1,anchor,...cand]; const mat=verts.map((x,i)=>verts.slice(0,i).map(y=>edge(x,y)+1));decks.push({verts,mat});\n    search([0, 1, anchor], cand, counts)'],
 ['    total_sites: Z.length,','    decks,total_sites: Z.length,'],
];
outer=outer.replace('const matches=inputs.sufficient.matches;',injections.map(([a,b])=>'src=adapt(src,'+JSON.stringify(a)+','+JSON.stringify(b)+');').join('\n')+'\nconst matches=inputs.sufficient.matches;');
outer=outer.slice(0,outer.indexOf('console.log(JSON.stringify({report:summary('))+'export default cliques.decks;\n';
const decks=(await import('data:text/javascript;base64,'+Buffer.from(outer,'utf8').toString('base64'))).default;
if(decks.length!==130)throw Error('wrong number of nonreal charts');
function batchSource(decks,b){
 const id=String(b).padStart(2,'0');
 const matrices=decks.filter((_,i)=>i%26===b).map(x=>JSON.stringify(x.mat));
 return ['import Conductor150Census','','namespace Erdos132.Conductor150.Census',
 'set_option maxRecDepth 200000','set_option maxHeartbeats 0','',
 'def rows'+id+' : List Matrix := [',matrices.join(',\n'),']','',
 'theorem rows'+id+'_checked : rows'+id+'.all verify = true := by decide','',
 'end Erdos132.Conductor150.Census',
 '#print axioms Erdos132.Conductor150.Census.rows'+id+'_checked',''].join('\n');
}
for(let b=0;b<26;b++){
 const id=String(b).padStart(2,'0'),file=new URL('./stock/Conductor150B'+id+'.lean',import.meta.url);
 if(fs.readFileSync(file,'utf8')!==batchSource(decks,b))throw Error('physical deck differs from exact native source '+id);
}
let all=0,large=0,maxSize=0;
const hist={};
for(const d of decks){
 function visit(c,remaining){
  all++;maxSize=Math.max(maxSize,c.length);
  if(c.length>=11){
   large++;
   const h=new Map();
   for(let i=0;i<c.length;i++)for(let j=0;j<i;j++){
    const v=d.mat[Math.max(c[i],c[j])][Math.min(c[i],c[j])];
    h.set(v,1+(h.get(v)||0));
   }
   const rare=[...h.values()].filter(q=>q<=c.length).length,k=[c.length,h.size,rare].join(':');
   hist[k]=1+(hist[k]||0);
  }
  for(let k=0;k<remaining.length;k++){
   const i=remaining[k];
   visit([...c,i],remaining.slice(k+1).filter(j=>d.mat[j][i]>0));
  }
 }
 visit([0,1,2],Array.from({length:d.verts.length-3},(_,i)=>i+3));
}
if(all!==731208||large!==8||maxSize!==11||hist['11:41:41']!==4||hist['11:46:46']!==4)throw Error('unexpected unpruned exact graph census');
console.log(JSON.stringify({physicalCharts:decks.length,partialCliques:all,atLeastEleven:large,maxSize,histogram:hist},null,2));
