#!/usr/bin/env node
function directSingleLineTemplates(){
 const edges=[];for(let j=1;j<7;j++)for(let i=0;i<j;i++)if(j>=3)edges.push([i,j]);
 const all=(1<<edges.length)-1;const patterns=[];
 for(let m1=0;m1<edges.length;m1++)for(let m2=0;m2<m1;m2++)for(let m3=0;m3<m2;m3++){
  const ids=[m1,m2,m3],points=new Set(ids.flatMap(i=>edges[i]));if(points.size!==6||[3,4,5,6].some(v=>!points.has(v)))continue;
  patterns.push({mask:ids.reduce((s,j)=>s|(1<<j),0),omitted:[0,1,2].find(v=>!points.has(v))});
 }
 const by=edges.map((_,i)=>patterns.filter(p=>p.mask&(1<<i))),templates=[],stack=[];let partitions=0;
 function enumerate(remaining){if(!remaining){partitions++;const parts=stack.slice().sort((a,b)=>a.mask-b.mask),groups=[0,1,2].map(c=>parts.map((p,i)=>p.omitted===c?7+i:-1).filter(i=>i>=0));
   if(parts.length!==6||groups.some(g=>g.length!==2))throw Error('unexpected partition');
   for(let parity=0;parity<2;parity++){const S=[[0,1,2]];for(let j=0;j<18;j++){const idx=parts.findIndex(p=>p.mask&(1<<j));S.push([...edges[j],7+idx]);}
    groups.forEach((g,i)=>S.push([i,...g]));for(let a=0;a<2;a++)for(let b=0;b<2;b++)S.push([groups[0][a],groups[1][b],groups[2][a^b^parity]]);templates.push(S);}
   return;
  }let i=0;while(!(remaining&(1<<i)))i++;for(const p of by[i])if((p.mask&remaining)===p.mask){stack.push(p);enumerate(remaining^p.mask);stack.pop();}
 }
 enumerate(all);return {patterns:patterns.length,partitions,templates};
}

function excludeSingleTriple(templates,numberOfPlanes=4){
 const rows=templates.map(S=>{const patterns=Array(6).fill(0);let e=0,b=-1,c=-1;
  for(let v=3;v<7;v++)for(let u=0;u<v;u++){
   const L=S.find(r=>r.includes(u)&&r.includes(v)),x=L.find(w=>w!==u&&w!==v)-7;
   if(x<0)throw Error('unexpected common triple');patterns[x]|=(1<<e++);
   if(u===3&&v===4)b=x;if(u===5&&v===6)c=x;
  }return {S,patterns,b:patterns[b],c:patterns[c]};
 });
 function compatible(P,Q,difference){
  if(difference===2&&P.b!==Q.b)return false;if(difference===3&&P.c!==Q.c)return false;
  for(const a of P.patterns)for(const b of Q.patterns){const both=a&b;if(a!==b&&both&&(both&(both-1)))return false;}
  return true;
 }
 const neighbor=[null,...[1,2,3].map(d=>rows.map(P=>new Set(rows.flatMap((Q,i)=>compatible(P,Q,d)?[i]:[]))))];
 let candidates=0,tooManyPlanes=0,tooManyDirections=0;const oversized={};
 for(const [a,P] of rows.entries())for(const b of neighbor[1][a])for(const c of neighbor[2][a])if(neighbor[3][b].has(c)){
  const fourth=numberOfPlanes===3?[-1]:[...neighbor[3][a]].filter(d=>neighbor[2][b].has(d)&&neighbor[1][c].has(d));
  for(const d of fourth){
   candidates++;const chosen=d===-1?[P,rows[b],rows[c]]:[P,rows[b],rows[c],rows[d]],frequency=new Map();
   for(const Q of chosen)for(const q of Q.patterns)frequency.set(q,(frequency.get(q)??0)+1);
   if([...frequency.values()].some(n=>n>=3)){tooManyPlanes++;continue;}
   const names=new Map([...frequency.keys()].map((m,i)=>[m,7+i]));
   const blocks=[];let failure=0;
   for(const Q of chosen){for(const line of Q.S){
    let B=new Set(line.map(v=>v<7?v:names.get(Q.patterns[v-7])));
    for(let i=0;i<blocks.length;i++){const previous=blocks[i];if(!previous)continue;let same=0;for(const w of previous)if(B.has(w))same++;
     if(same>=2){B=new Set([...B,...previous]);blocks[i]=null;i=-1;}}
    if(B.size>6){failure=B.size;break;}blocks.push(B);
   }if(failure)break;}
   if(failure){tooManyDirections++;oversized[failure]=(oversized[failure]??0)+1;}else throw Error('potentially compatible quadruple');
  }
 }
 return {candidates,tooManyPlanes,tooManyDirections,oversized};
}
const local = directSingleLineTemplates();
const verdict = excludeSingleTriple(local.templates,4);
const tripleVerdict = excludeSingleTriple(local.templates,3);
if (local.patterns !== 36 || local.partitions !== 120 || local.templates.length !== 240 ||
    tripleVerdict.candidates !== 7488 || tripleVerdict.tooManyPlanes !== 7296 || tripleVerdict.tooManyDirections !== 192 ||
    verdict.candidates !== 14208 || verdict.tooManyPlanes !== 13824 || verdict.tooManyDirections !== 384) {
  throw Error("the finite verdict changed");
}
console.log(JSON.stringify({matchingPatterns:local.patterns,partitions:local.partitions,templates:local.templates.length,three:tripleVerdict,four:verdict}, null, 2));
