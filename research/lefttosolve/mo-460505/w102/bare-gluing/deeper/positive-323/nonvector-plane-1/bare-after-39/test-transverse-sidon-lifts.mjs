import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
export function liftedSidonCensus(A,cat,orig,physical,from,to) {
 const {plus,minus,axis,rep,neg}=A,N=2187,known=new Int16Array(N).fill(-1);
 for(const [d,t]of orig)known[d]=t;
 const span=[0];for(const b of cat.basis){const l=span.length;for(const y of [b,neg[b]])for(let i=0;i<l;i++)span.push(plus(span[i],y));}
 const isSpan=new Uint8Array(N);for(const x of span)isSpan[x]=1;
 const directions=[];for(let x=1;x<N;x++)if(rep[x]===x&&!isSpan[x])directions.push(x);
 if(span.length!==729||directions.length!==729||from<0||to>729||from>=to)throw Error('Invalid complementary kernel range');
 const roots=new Set(cat.required),graphs=cat.graphs.map(r=>{
  const q=[...cat.required,...r.points.filter(x=>!roots.has(x))];
  if(q.length!==27)throw Error('Bad graph');const index=new Int8Array(N).fill(-1);q.forEach((x,i)=>index[x]=i);
  return {q,index};
 });
 const codes=[],remaining=[],counts={physical:0,pair:0,search:0,positive:0},rootTriples=cat.required;
 for(let hi=from;hi<to;hi++){
  const h=directions[hi],proj=new Int16Array(N),ht=new Int8Array(N);
  for(const y of span){proj[y]=y;for(let a=1;a<3;a++){const x=plus(y,a===1?h:neg[h]);proj[x]=y;ht[x]=a;}}
  for(let gi=0;gi<graphs.length;gi++){
   const {q,index}=graphs[gi],pt=new Int16Array(81),dom=new Int8Array(27),firstGone=[];
   for(let i=0;i<27;i++){
    pt[3*i]=q[i];pt[3*i+1]=plus(q[i],h);pt[3*i+2]=minus(q[i],h);
    for(let j=0;j<(i<rootTriples.length?1:3);j++)if(physical[pt[3*i+j]]!==2)dom[i]|=1<<j;
    if(!dom[i]){firstGone.push(i);break;}
   }
   if(firstGone.length){counts.physical++;codes.push(1+firstGone[0]);continue;}
   function joinOK(x,y,ds){
    const t=known[axis(x,y)];if(t<0)return true;
    const z=minus(t,plus(x,y)),k=index[proj[z]];
    return k>=0&&(ds[k]&(1<<ht[z]))!==0;
   }
   for(let i=rootTriples.length;i<27;i++){
    for(let a=0;a<3;a++)if((dom[i]>>a)&1){
     const x=pt[3*i+a];for(const y of rootTriples)if(!joinOK(x,y,dom)){dom[i]&=~(1<<a);break;}
    }
    if(!dom[i]){firstGone.push(i);break;}
   }
   if(firstGone.length){counts.pair++;codes.push(28+firstGone[0]);continue;}
   let nodes=0;const sols=[];
   function solve(ds){
    nodes++;
    let changed=true;while(changed){changed=false;
     for(let i=0;i<27;i++)for(let j=0;j<27;j++)if(i!==j){
      for(let a=0;a<3;a++)if((ds[i]>>a)&1){
       const x=pt[3*i+a];let feasible=false;
       for(let b=0;b<3;b++)if(((ds[j]>>b)&1)&&joinOK(x,pt[3*j+b],ds)){feasible=true;break;}
       if(!feasible){ds[i]&=~(1<<a);if(!ds[i])return;changed=true;}
      }
     }
    }
    let ix=-1;for(let i=0;i<27;i++)if(ds[i]&(ds[i]-1)){if(ix<0||ds[ix]===7&&ds[i]!==7)ix=i;}
    if(ix<0){sols.push([...ds].map((m,i)=>pt[3*i+(m===1?0:m===2?1:2)]));return;}
    for(let a=0;a<3;a++)if((ds[ix]>>a)&1){const s=ds.slice();s[ix]=1<<a;solve(s);}
   }
   solve(dom);remaining.push({kernel_index:hi,h,graph:gi,nodes,sols});
   if(sols.length){counts.positive++;codes.push(56);}else{counts.search++;codes.push(55);}
  }
 }
 return {from,to,graphs:graphs.length,first_kernel:directions[from],last_kernel:directions[to-1],counts,codes,remaining};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [catalogue,from,to,out]=process.argv.slice(2);if(!out)throw Error('Expected CATALOGUE FIRST_KERNEL EXCLUSIVE_END OUTPUT');const c=prepare(),g=JSON.parse(readFileSync(catalogue));
 const r=liftedSidonCensus(c.A,g,c.initial,c.row,Number(from),Number(to));r.codes_base64=Buffer.from(r.codes).toString('base64');delete r.codes;writeFileSync(out,JSON.stringify(r)+'\n');
}
