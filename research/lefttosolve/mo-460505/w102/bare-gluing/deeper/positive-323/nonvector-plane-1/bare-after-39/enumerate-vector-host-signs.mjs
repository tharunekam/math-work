import {pathToFileURL} from 'node:url';
export function coordinates(){const n=2187,add=new Int16Array(n*n),neg=new Int16Array(n),rep=new Int16Array(n);for(let x=0;x<n;x++)for(let y=0;y<n;y++)add[n*x+y]=(x+y)%3+3*add[n*Math.floor(x/3)+Math.floor(y/3)];const plus=(x,y)=>add[x*n+y];for(let i=0;i<n;i++){neg[i]=plus(i,i);rep[i]=Math.min(i,neg[i]);}const minus=(x,y)=>plus(x,neg[y]),axis=(x,y)=>rep[minus(x,y)];return {plus,minus,axis,neg,rep};}
export function enumeratePG2Templates(A){
  const {plus,minus,rep,neg,axis}=A,axes=[];for(let x=1;x<27;x++)if(rep[x]===x)axes.push(x);
  const templates=[],hist={},shapes={};let caps=0;
  for(let i=3;i<axes.length;i++)for(let j=2;j<i;j++)for(let k=1;k<j;k++)for(let h=0;h<k;h++){
    const short=[axes[i],axes[j],axes[k],axes[h]].sort((a,b)=>a-b),sc=new Set(short);
    if(short.some((a,idx)=>short.slice(idx+1).some(b=>sc.has(rep[plus(a,b)])||sc.has(rep[minus(a,b)]))))continue;
    caps++;const D=new Int16Array(27).fill(-1);for(const d of short)D[d]=0;
    function visit(){
      const d=axes.find(x=>D[x]<0);
      if(d===undefined){const scheme=axes.map(q=>[q,D[q]]);templates.push(scheme);return;}
      for(let t=1;t<27;t++)if(!sc.has(rep[t])&&t!==d&&t!==neg[d]){
        const e=rep[plus(d,t)],f=rep[minus(d,t)];if(D[e]>=0||D[f]>=0)continue;
        D[d]=D[e]=D[f]=t;visit();D[d]=D[e]=D[f]=-1;
      }
    }visit();
  }
  const bySupport=new Map();for(const tpl of templates){
    const key=tpl.filter(([,t])=>t).map(([d,t])=>d+':'+rep[t]).join();
    if(!bySupport.has(key))bySupport.set(key,tpl);
    const os=[];for(const [d,t] of tpl)if(t&&d===Math.min(d,rep[plus(d,t)],rep[minus(d,t)]))os.push([d,t]);
    const holes=new Set(os.map(([,t])=>rep[t]));hist[holes.size]=(hist[holes.size]||0)+1;
  }
  return {axes,caps,templates,projection_templates:bySupport.size,distinct_hole_counts:hist};
}
export function classifyPG2(A,enumeration){
  const {plus,minus,rep,neg,axis}=A,axes=enumeration.axes,keys=new Set(enumeration.templates.map(t=>t.map(p=>p[1]).join())),classes=[];
  while(keys.size){
    const first=keys.values().next().value,vals=first.split(',').map(Number),template=axes.map((a,i)=>[a,vals[i]]),orbit=new Set();let gl=0,stabilizer=0;
    for(let u=1;u<27;u++)for(let v=1;v<27;v++)if(rep[u]!==rep[v]){
      const span=new Set();for(const a of [0,u,neg[u]])for(const b of [0,v,neg[v]])span.add(plus(a,b));
      for(let w=1;w<27;w++)if(!span.has(w)){
        gl++;const M=new Int8Array(27),image=new Int8Array(27);
        const x=[0,u,neg[u]],y=[0,v,neg[v]],z=[0,w,neg[w]];
        for(let i=0;i<27;i++)M[i]=plus(x[i%3],plus(y[Math.floor(i/3)%3],z[Math.floor(i/9)]));
        for(const [d,t] of template)image[rep[M[d]]]=M[t];
        const k=axes.map(d=>image[d]).join();if(k===first)stabilizer++;orbit.add(k);
      }
    }
    for(const k of orbit)if(!keys.delete(k))throw Error('unlisted or previously classified native pattern');
    const T=Array.from({length:27},()=>new Int8Array(27)),D=new Map(template),hulls={};for(let i=1;i<27;i++)for(let j=0;j<i;j++)T[i][j]=T[j][i]=minus(D.get(axis(i,j)),plus(i,j));
    for(let i=2;i<27;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++)if(T[i][j]!==k){
      const a=[i,j,k],seen=new Set(a);for(let x=1;x<a.length;x++)for(let y=0;y<x;y++){const n=T[a[x]][a[y]];if(!seen.has(n)){seen.add(n);a.push(n);}}
      hulls[a.length]=(hulls[a.length]||0)+1;
    }
    classes.push({representative:template,linear_maps:gl,stabilizer,orbit:orbit.size,noncollinear_hulls:hulls});
  }
  return classes;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const A=coordinates(),e=enumeratePG2Templates(A),orbits=classifyPG2(A,e);
 if(e.caps!==234||e.templates.length!==3744||e.distinct_hole_counts[3]!==3744||orbits.length!==1||orbits[0].stabilizer!==3||orbits[0].noncollinear_hulls[27]!==2808)throw Error('Reconstruction failed');
 console.log(JSON.stringify({caps:e.caps,signed_templates:e.templates.length,unoriented_templates:e.projection_templates,distinct_holes:e.distinct_hole_counts,orbits}));
}
