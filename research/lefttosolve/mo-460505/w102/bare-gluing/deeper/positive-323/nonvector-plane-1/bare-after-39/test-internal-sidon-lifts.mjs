import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function internalSidonLifts(A,cat,frames,original,kernel){
 const {plus,minus,neg,axis}=A,N=2187,h=kernel,frameSet=frames.find(r=>r.h===h);if(!frameSet?.frames?.length)throw Error('Empty projection family');
 const H=[0];for(const p of cat.basis){const n=H.length;for(const b of [p,neg[p]])for(let i=0;i<n;i++)H.push(plus(H[i],b));}
 const un=new Uint8Array(N);for(const v of H)un[v]=1;
 const project=x=>Math.min(x,plus(x,h),minus(x,h)),extra=[];for(let x=0;x<N;x++)if(project(x)===x&&!un[x])extra.push(x);
 if(extra.length!==486)throw Error('Wrong set of quotient complements');
 const root=cat.required,rootProj=root.map(project),rootSet=new Set(rootProj),lookup=new Int8Array(N).fill(-1),seen=new Set();
 const D=new Int16Array(N).fill(-1),J=new Int16Array(N*N).fill(-1);
 for(const [d,t]of original)D[d]=t;
 for(let x=0;x<N;x++)for(let y=0;y<x;y++){const t=D[axis(x,y)];if(t>=0)J[x*N+y]=J[y*N+x]=minus(t,plus(x,y));}
 const codes=[],remaining=[],stats={};
 for(let fi=0;fi<frameSet.frames.length;fi++){
  const f=frameSet.frames[fi];
  for(const v of extra){
   const Q=f.extension.map(([b,c])=>project(c===0?b:c===1?plus(b,v):minus(b,v))).sort((a,b)=>a-b),key=Q.join(',');
   if(seen.has(key)){codes.push(-2);continue;}seen.add(key);
   if(new Set(Q).size!==27||rootProj.some(x=>!Q.includes(x)))throw Error('Unrooted graph');
   const U=[...root,...Q.filter(x=>!rootSet.has(x))],phys=new Int16Array(81),dom=new Uint8Array(27);
   for(let i=0;i<27;i++){phys[i*3]=U[i];phys[i*3+1]=plus(U[i],h);phys[i*3+2]=minus(U[i],h);dom[i]=i<9?1:7;for(let a=0;a<(i<9?1:3);a++)lookup[phys[3*i+a]]=3*i+a;}
   let dead=-1,round=0;
   while(dead<0){
    let changed=false;round++;
    for(let i=0;i<27&&dead<0;i++)for(let a=0;a<3;a++)if((dom[i]>>a)&1){
     const x=phys[3*i+a];let ok=true;
     for(let j=0;j<27;j++)if(i!==j){let has=false;
      for(let b=0;b<3;b++)if((dom[j]>>b)&1){
       const z=J[x*N+phys[3*j+b]];if(z<0){has=true;break;}
       const code=lookup[z],index=Math.floor(code/3);if(code>=0&&index!==i&&index!==j&&((dom[index]>>(code%3))&1)){has=true;break;}
      }
      if(!has){ok=false;break;}
     }
     if(!ok){dom[i]&=~(1<<a);changed=true;if(!dom[i]){dead=i;break;}}
    }
    if(!changed)break;
   }
   if(dead<0){codes.push(-1);remaining.push({frame:fi,extra:v,points:Q,domains:[...dom]});}
   else{codes.push(round*32+dead);stats[round]=(stats[round]||0)+1;}
   for(const x of phys)lookup[x]=-1;
  }
 }
 return {h,frames:frameSet.frames.length,complements:extra.length,parameter_pairs:codes.length,distinct_projected_graphs:seen.size,removed_by_round:stats,remaining,codes};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [cat,frames,h,out]=process.argv.slice(2);if(!out)throw Error('Expected CATALOGUE FRAMES KERNEL OUTPUT');const e=literalSpecimen323(),r=internalSidonLifts(e.A,JSON.parse(readFileSync(cat)),JSON.parse(readFileSync(frames)),e.orig,Number(h));const b=Buffer.alloc(2*r.codes.length);r.codes.forEach((x,i)=>b.writeInt16LE(x,2*i));r.codes_le_base64=b.toString('base64');delete r.codes;writeFileSync(out,JSON.stringify(r)+'\n');}
