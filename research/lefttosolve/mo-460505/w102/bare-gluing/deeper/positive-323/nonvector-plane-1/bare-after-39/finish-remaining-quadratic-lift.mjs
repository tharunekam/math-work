import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function finishSidonLift(A,roots,record,original,physical=null) {
 const {plus,minus,axis}=A,N=2187,h=record.h,project=x=>Math.min(x,plus(x,h),minus(x,h));
 const base=new Set(roots.map(project)),u=[...roots,...record.points.filter(x=>!base.has(x))],q=u.map(x=>[x,plus(x,h),minus(x,h)]),idx=new Int16Array(N).fill(-1);
 q.forEach((row,j)=>row.forEach((p,a)=>idx[p]=3*j+a));const constraints=[];
 for(let i=0;i<27;i++)for(let j=i+1;j<27;j++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){
  const x=q[i][a],y=q[j][b],d=axis(x,y);if(!original.has(d))continue;const t=original.get(d),z=minus(t,plus(x,y)),k=idx[z];
  constraints.push({i,j,a,b,x,y,d,t,z,k:k<0?-1:Math.floor(k/3),c:k<0?-1:k%3});
 }
 const nodes=[],solutions=[];
 function search(dom,path){
  const steps=[];
  while(true){
   let change=false;
   for(const r of constraints){
    if(!(dom[r.i]&(1<<r.a))||!(dom[r.j]&(1<<r.b)))continue;
    const permitted=r.k>=0&&r.k!==r.i&&r.k!==r.j&&(dom[r.k]&(1<<r.c));
    if(!permitted){
     if(dom[r.i]===(1<<r.a)){dom[r.j]&=~(1<<r.b);steps.push(['remove',r.j,r.b,r.i,r.a,r.z]);change=true;if(!dom[r.j]){nodes.push({path,steps,empty:r.j});return;}}
     else if(dom[r.j]===(1<<r.b)){dom[r.i]&=~(1<<r.a);steps.push(['remove',r.i,r.a,r.j,r.b,r.z]);change=true;if(!dom[r.i]){nodes.push({path,steps,empty:r.i});return;}}
    }else if(dom[r.i]===(1<<r.a)&&dom[r.j]===(1<<r.b)&&dom[r.k]!==1<<r.c){
      dom[r.k]=1<<r.c;steps.push(['force',r.k,r.c,r.i,r.a,r.j,r.b,r.z]);change=true;
    }
   }
   if(!change)break;
  }
  let best=-1;for(let i=0;i<27;i++)if(dom[i]&(dom[i]-1)){if(best<0||dom[best]===7&&dom[i]!==7)best=i;}
  if(best<0){const points=dom.map((m,i)=>q[i][m===1?0:m===2?1:2]);solutions.push(points);nodes.push({path,steps,solution:solutions.length-1});return;}
  const mask=dom[best];nodes.push({path,steps,branch:best,mask});for(let a=0;a<3;a++)if((mask>>a)&1){const next=dom.slice();next[best]=1<<a;search(next,[...path,[best,a]]);}
 }
 const dom=q.map((ys,i)=>(i<9?1:7)&ys.reduce((m,x,j)=>m|(!physical||physical[x]!==2?1<<j:0),0));
 if(dom.includes(0))nodes.push({path:[],empty_physical:dom.indexOf(0)});else search(dom,[]);
 return {h,points:record.points,rows:q,known_signed_pair_choices:constraints.length,uses_physical:!!physical,nodes,solutions};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [record,output]=process.argv.slice(2);if(!output)throw Error('Expected LAST_CANDIDATE OUTPUT');const e=literalSpecimen323();
 const raw=JSON.parse(readFileSync(record));writeFileSync(output,JSON.stringify(finishSidonLift(e.A,[0,11,243,322,416,892,901,1781,2022],raw,e.orig))+'\n');
}
