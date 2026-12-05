// Replay translated configurations on F_3^7 incidence ledgers and extract period constraints.
export function classifyTranslations({flags,absolute,conditional,native,table}) {
  const N=2187,F=3481;
  if(flags.length!==N*F || absolute.length!==Math.ceil(N*N/8) || conditional.length!==absolute.length)throw Error('ledger dimensions');
  const T=Int16Array.from(native),sum=new Uint16Array(N*N),neg=new Uint16Array(N),rep=new Uint16Array(N);
  for(let a=0;a<N;a++)for(let b=0;b<N;b++)sum[N*a+b]=(a+b)%3+3*sum[N*(a/3|0)+(b/3|0)];
  const add=(a,b)=>sum[N*a+b],sub=(a,b)=>add(a,neg[b]),bit=(m,d,t)=>m[(d*N+t)>>3]>>((d*N+t)&7)&1;
  for(let a=0;a<N;a++){neg[a]=add(a,a);rep[a]=Math.min(a,neg[a]);}
  for(const [d,t] of table)T[d]=T[neg[d]]=t;
  const pts=Array.from({length:F},()=>[]), pairs=Array.from({length:N},()=>[]);
  for(let f=0;f<F;f++){
    for(let p=0;p<N;p++)if(flags[f*N+p]===1)pts[f].push(p);
    for(const x of pts[f])for(const y of pts[f])if(x!==y)pairs[sub(y,x)].push(f*N+x);
  }
  const keys=new Map(),seen=new Set(),edges=[],forced=new Map(),aux=new Map(),adj=Array.from({length:F},()=>[]);
  function signedFailure(axis,t){
    return T[axis]>=0 && T[axis]!==t ? 'assigned' : bit(absolute,axis,t)?'absolute':bit(conditional,axis,t)?'conditional':null;
  }
  function nonlinearity(a,b,p){
    const t=add(a,b);
    for(const d of [rep[a],rep[b],rep[sub(a,b)]]) {
      const reason=signedFailure(d,t);
      if(reason)return {reason,axis:d,total:t};
    }
    if(t && T[rep[t]]===0)return {reason:'short hole',axis:rep[t],total:t};
    const key=a*N+b;
    if(!aux.has(key)){
      let witness=null;
      const triple=[0,a,b];
      for(let i=0;i<3 && !witness;i++){
        const x=triple[i],y=triple[(i+1)%3],z=triple[(i+2)%3];
        for(const cell of pairs[sub(y,x)]){
          const h=cell/N|0,s=sub(cell%N,x);
          if(flags[h*N+add(z,s)]===2){witness={h,s};break;}
        }
      }
      aux.set(key,witness);
    }
    const w=aux.get(key);
    return w?{reason:'physical',plane:w.h,shift:sub(w.s,p)}:null;
  }
  let distinguished=0;
  for(let f=0;f<F;f++)for(const p of pts[f])for(let j=0;j<pts[f].length;j++){
    const u=pts[f][j];if(u===p)continue;
    for(let k=j+1;k<pts[f].length;k++){
      const v=pts[f][k];if(v===p)continue;
      let a=sub(u,p),b=sub(v,p);if(a>b)[a,b]=[b,a];
      const key=N*a+b,prior=keys.get(key)||[];
      for(const cell of prior){
        const h=cell/N|0,s=sub(cell%N,p);
        if(f===h && !s)continue;
        const id=(f*F+h)*N+s;
        if(seen.has(id))continue;
        seen.add(id);
        const common=pts[f].filter(x=>flags[h*N+add(x,s)]===1);
        if(common.length<3)throw Error('alignment');
        const fx=pts[f].find(x=>flags[h*N+add(x,s)]===2),hy=fx===undefined?pts[h].find(y=>flags[f*N+sub(y,s)]===2):undefined;
        if(fx!==undefined || hy!==undefined){
          distinguished++;
          if(common.length>=4)return {impossible:'four common points in distinct planes',f,h,s,common,fx,hy};
          const t=add(add(common[0],common[1]),common[2]);
          const axes=common.map((x,j)=>rep[sub(x,common[(j+1)%3])]);
          const d=Math.min(...axes),line=d*N+t;
          if(!forced.has(line))forced.set(line,{d,t,f,h,s,common,fx,hy});
        }
        const proof=common.length>=4?{reason:'four'}:nonlinearity(a,b,p);
        if(!proof)continue;
        if(fx!==undefined || hy!==undefined)return {impossible:'identified planes disagree',f,h,s,common,fx,hy,proof};
        const index=edges.length;
        edges.push({f,h,s,common:common.slice(0,4),proof});
        adj[f].push([index,1]);adj[h].push([index,-1]);
      }
      prior.push(f*N+p);if(!keys.has(key))keys.set(key,prior);
    }
  }
  const phi=new Int16Array(F).fill(-1),priorEdge=new Int32Array(F).fill(-1),periodWitness=new Map();
  for(let root=0;root<F;root++)if(phi[root]<0){
    phi[root]=0;const q=[root],componentPeriods=new Set();
    for(let j=0;j<q.length;j++){
      const f=q[j];
      for(const [id,dir] of adj[f]){
        const e=edges[id],h=dir===1?e.h:e.f,s=dir===1?e.s:neg[e.s];
        const proposed=add(phi[f],s);
        if(phi[h]<0){phi[h]=proposed;priorEdge[h]=id;q.push(h);continue;}
        const d=rep[sub(proposed,phi[h])];
        if(!d)continue;
        componentPeriods.add(d);
        if(!periodWitness.has(d)){
          const path=x=>{const out=[];while(priorEdge[x]>=0){const i=priorEdge[x],ed=edges[i];out.push(i);x=x===ed.f?ed.h:ed.f;}return out;};
          periodWitness.set(d,{d,root,from:f,to:h,edge:id,first:path(f),second:path(h)});
        }
      }
    }
    if(componentPeriods.size>1)return {impossible:'independent periods of a nonvector plane',periods:[...componentPeriods],periodWitness:[...periodWitness.values()],edges};
  }
  const forcedCells=new Map(),conflicts=[];
  for(const w of forced.values()){
    const {d,t}=w;
    for(const a of new Set([d,rep[add(d,t)],rep[sub(d,t)]])){
      if(forcedCells.has(a)&&forcedCells.get(a)!==t)conflicts.push([a,t,'other forced line']);
      const reason=signedFailure(a,t);if(reason)conflicts.push([a,t,reason]);
      forcedCells.set(a,t);
    }
  }
  for(const [d] of periodWitness){
    const reason=signedFailure(d,0);
    if(reason||forcedCells.has(d)&&forcedCells.get(d)!==0)conflicts.push([d,0,reason||'long forced line']);
  }
  const unknownLines=[...forced.values()].filter(w=>T[w.d]!==w.t);
  const unknownPeriods=[...periodWitness.keys()].filter(d=>T[d]!==0);
  return {alignments:seen.size,distinguished,identities:edges.length,forcedLines:forced.size,periods:[...periodWitness.keys()],unknownLines,unknownPeriods,conflicts,
    witnesses:unknownPeriods.length||conflicts.length?{edges,periodWitness:[...periodWitness.values()],forced:[...forced.values()]}:undefined};
}
