import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function replayLiftWithBinaryPairs(A,cat,orig,start,stop,physical=null) {
 const N=2187,join=new Int16Array(N*N).fill(-1),bad=new Int16Array(N).fill(-1);
 for(const [d,t]of orig)bad[d]=t;
 for(let x=0;x<N;x++)for(let y=0;y<x;y++){const t=bad[A.axis(x,y)];if(t>=0)join[x*N+y]=join[y*N+x]=A.minus(t,A.plus(x,y));}
 const span=new Set([0]);for(const b of cat.basis)for(const a of [...span]){span.add(A.plus(a,b));span.add(A.minus(a,b));}
 const ds=[];for(let h=1;h<N;h++)if(!span.has(h)&&h<A.neg[h])ds.push(h);
 const anchor=new Set(cat.required),shapes=cat.graphs.map(g=>[...cat.required,...g.points.filter(x=>!anchor.has(x))]),unresolved=[],stats={},encoded=[];
 for(let n=start;n<stop;n++){
  const h=ds[n],loc=new Int8Array(N).fill(-1);
  for(let gi=0;gi<shapes.length;gi++){
   const r=shapes[gi],P=new Int16Array(81),options=new Uint8Array(27);
   for(let j=0;j<27;j++){const q=r[j];P[3*j]=q;P[3*j+1]=A.minus(q,h);P[3*j+2]=A.plus(q,h);
    for(let a=0;a<(anchor.has(q)?1:3);a++){const x=P[3*j+a];if(!physical||physical[x]!==2){options[j]|=1<<a;loc[x]=3*j+a;}}
   }
   let stage=0;
   function compatible(x,y,i,j){
    const z=join[x*N+y];if(z<0)return true;
    const u=loc[z];if(u<0)return false;
    const k=Math.floor(u/3);return k!==i&&k!==j&&((options[k]>>(u%3))&1)!==0;
   }
   let failed=options.includes(0),round=0;
   while(!failed){
    round++;let change=false;
    for(let i=26;i>=0&&!failed;i--)for(let a=0;a<3;a++)if((options[i]>>a)&1){
     const x=P[3*i+a];let valid=true;
     for(let j=0;j<27;j++)if(i!==j){let supporting=false;for(let b=0;b<3;b++)if((options[j]>>b)&1&&compatible(x,P[3*j+b],i,j)){supporting=true;break;}if(!supporting){valid=false;break;}}
     if(!valid){options[i]^=1<<a;change=true;if(!options[i]){failed=true;stage=round*32+i;break;}}
    }
    if(!change)break;
   }
   if(!failed)unresolved.push({graph:gi,kernel:n,h,domains:[...options]});else stats[round]=(stats[round]||0)+1;
   encoded.push(failed?stage:-1);for(const x of P)loc[x]=-1;
  }
 }
 return {start,stop,stats,encoded,unresolved,uses_physical:!!physical};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [cat,start,stop,out]=process.argv.slice(2);if(!out)throw Error('Expected CATALOGUE START EXCLUSIVE_END OUTPUT');
 const e=literalSpecimen323(),r=replayLiftWithBinaryPairs(e.A,JSON.parse(readFileSync(cat)),e.orig,Number(start),Number(stop));
 const buf=Buffer.alloc(2*r.encoded.length);r.encoded.forEach((x,i)=>buf.writeInt16LE(x,2*i));r.encoded_le_base64=buf.toString('base64');delete r.encoded;
 writeFileSync(out,JSON.stringify(r)+'\n');
}
