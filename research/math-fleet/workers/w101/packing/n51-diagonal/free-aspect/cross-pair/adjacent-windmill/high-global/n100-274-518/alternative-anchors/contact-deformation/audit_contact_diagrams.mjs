import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import crypto from 'node:crypto';
import {contactEquations,testDiagram,makePermitted,disjointSlotCovers,orientationsFromLabels} from './contact_equations.mjs';
const fromRepo=id=>JSON.parse(execFileSync('git',['cat-file','blob',id],{encoding:'utf8',maxBuffer:32*1024*1024}));
const index=JSON.parse(readFileSync(new URL('./checked-17610-contact-diagrams.json',import.meta.url),'utf8'));
const data=fromRepo('53b3bf8cbc46d64f027a9fb176d1fb28b990c1e7');
const permitted=makePermitted(data.anchors,data.rows);
let total=0,union=0,exact=0,cells=0;
for(const [path,blob,count,digest,nextSlots,nextUnion] of index.sources){
 const input=fromRepo(blob),boards=Array.isArray(input)?input:input.boards,rows=[];
 if(boards.length!==count)throw Error('source count '+blob);
 let batchSlots=0,batchUnion=0;
 for(let i=0;i<count;i++){
  const b=boards[i],side=b.side??b[1],raw=b.tiles??b[2],poses=raw.map(a=>a.slice(1));
  if(new Set(raw.map(q=>q[0])).size!==raw.length)throw Error('duplicate source tile');
  const cuts=[...new Set(poses.flatMap(([x,y,w,h])=>[x,x+w]))].sort((a,b)=>a-b);
  if(cuts[0]!==0||cuts.at(-1)!==side)throw Error('geometry frame');
  for(const x of cuts.slice(0,-1)){
    const used=poses.filter(p=>p[0]<=x&&x<p[0]+p[2]).sort((p,q)=>p[1]-q[1]);
    let h=0;for(const p of used){if(p[1]!==h)throw Error('geometry collision');h+=p[3];}if(h!==side)throw Error('geometry height');
  }
  for(const axis of [poses,poses.map(([x,y,w,h])=>[y,x,h,w])]){
   const eq=contactEquations(axis,side),v=orientationsFromLabels(eq,side,raw.map(q=>q[0]));
   if(v.some((z,j)=>z!==eq.det*BigInt(axis[j][2]-axis[j][3])))throw Error('original signs');
  }
  const f=testDiagram(poses,side,518,permitted);
  batchSlots+=f.allSlots;batchUnion+=f.cover.length;
  for(const id of f.cover){
   const owner=permitted.owners[id],choices=f.slots.map(labels=>labels.flatMap(k=>(owner.labels.get(k)??[]).map(m=>[k,m])));
   const answer=disjointSlotCovers(owner.raw,choices);
   if(answer.capped)throw Error('unfinished exact cover');
   exact+=answer.complete;
  }
  rows.push([i,b.mask??b[0],side,poses.length,f.axis,f.nodeCounts,f.frame,f.allSlots,f.cover,f.uncovered??[]]);
  cells+=side*side;
 }
 const body=JSON.stringify({source:{path,blob},scope:'rational signs and both-axis eligible short labels, including every compatible descendant',rows})+'\n';
 const hash=crypto.createHash('sha256').update(body).digest('hex');
 if(hash!==digest||batchSlots!==nextSlots||batchUnion!==nextUnion)throw Error('replay mismatch '+blob);
 total+=count;union+=batchUnion;
}
if(total!==17610||union!==3||exact!==0||cells!==583550084)throw Error('aggregate disagreement');
console.log(JSON.stringify({total,sourceCells:cells,union,exact}));