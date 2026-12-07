import {population32} from '../../frontier.mjs';
import {cap23} from '../mixed.mjs';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
function shifted(m,_high,p){return p>=32||p<=-32?0:p<0?m<<-p:m>>>p;}
export function negativeContexts(positive,cap,includeUnary=false){
 const N=1<<22,up=new Uint8Array(N),full=(1<<23)-1;
 for(const [m] of positive)up[m]=1;
 for(let b=1;b<N;b*=2)for(let lo=0;lo<N;lo+=2*b)for(let n=0;n<b;n++)up[lo+b+n]|=up[lo+n];
 const rows=[],bySize=Array.from({length:23},()=>[0,0,0]);let low=0,internallyBlocked=0,reached=0;
 for(let m=0;m<N;m++){if(up[m]){reached++;continue;}
   const k=population32(m);if(k<6){low++;continue;}if(cap[m]!==k){internallyBlocked++;continue;}
   let holes=0;for(let d=1;d<=14;d++)holes|=shifted(m,0,22-d)&shifted(m,0,22-2*d)&shifted(m,0,22-3*d);
   const av=full&~holes,need=20-k;bySize[k][0]++;
   if(cap[av]<need){bySize[k][1]++;if(!includeUnary)continue;}else bySize[k][2]++;rows.push([m,av,need]);
 }
 return {rows,bySize,low,internallyBlocked,reached};
}
export function projectedEdges(){
 const all=[];for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){
  let n=0,f=0;for(let x=a,j=0;j<4;j++,x+=d){if(x<22)n|=1<<x;else f|=1<<(x-22);}
  if(n&&population32(f)>=2)all.push([n,f,a,d]);}
 return all;
}
export function cutFar(m,av,need,cap,global,record=false){
 const edges=global.filter(([n,f])=>(m&n)===n&&(av&f)===f).sort((a,b)=>population32(a[1])-population32(b[1])||a[1]-b[1]);
 const minimal=[];for(const row of edges)if(!minimal.some(q=>(q[1]&row[1])===q[1]))minimal.push(row);
 const no=new Map,program=[];let calls=0,misses=0,memoHits=0;
 function go(x){
   calls++;if(cap[x]<need){misses++;return 0;}
   const known=no.get(x);if(known!==undefined){memoHits++;return known;}
   let chosen=null,maxScore=-1;
   for(const row of minimal){const e=row[1];if((x&e)!==e)continue;
    let cuts=0;for(let t=e;t;t&=t-1)if(cap[x^(t&-t)]<need)cuts++;
    let score=4*cuts-population32(e)+4;if(score>maxScore){maxScore=score;chosen=row;}if(cuts===2&&population32(e)===2)break;}
   if(!chosen)throw Error('physical negation failed: '+[m,x,need]);
   const children=[];for(let y=chosen[1];y;y&=y-1)children.push(go(x^(y&-y)));
   const index=no.size+1;no.set(x,index);if(record)program.push([x,chosen[2],chosen[3],children]);return index;
 }
 const root=go(av);return {root,calls,misses,memoHits,states:no.size,program};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const {decodeFootprint}=await import(pathToFileURL(process.argv[2]).href);
 const fp=decodeFootprint(Buffer.from(readFileSync(process.argv[3],'utf8').trim(),'base64'));
 const cap=cap23(),global=projectedEdges(),{rows,...counts}=negativeContexts(fp.yes,cap);
 const result={contexts:rows.length,states:0,calls:0,ordinary_capacity_exits:0,memo_hits:0,max_states:-1,max_case:null};
 for(const [m,av,need] of rows){const r=cutFar(m,av,need,cap,global);
   result.states+=r.states;result.calls+=r.calls;result.ordinary_capacity_exits+=r.misses;result.memo_hits+=r.memoHits;
   if(r.states>result.max_states){result.max_states=r.states;result.max_case=m;}}
 console.log(JSON.stringify({counts,result},null,2));}
