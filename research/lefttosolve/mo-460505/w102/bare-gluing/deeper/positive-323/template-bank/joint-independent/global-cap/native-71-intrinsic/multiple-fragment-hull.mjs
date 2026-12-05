export function sampleNativeData(catalogue,fixed) {
  const N=2187,A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3|0)+(y/3|0)];
  const add=(x,y)=>A[N*x+y],sub=(x,y)=>add(x,opp[y]);
  for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
  const occupied=new Set([1]),D=new Int16Array(N).fill(-1),initial=[];
  const point=(i,p)=>3*catalogue.rows[i].reduce((v,a)=>3*v+a,0)+(catalogue.phases[i]+p)%3;
  function line(d,t){if(D[d]>=0&&D[d]!==t)throw Error('conflicting geometry');D[d]=D[opp[d]]=t;}
  line(1,0);
  for(const[i,j,k]of catalogue.specification) {
    const x=point(i,0),y=point(j,0),z=point(k,1),t=add(x,add(y,z));
    const axes=[rep[sub(y,x)],rep[sub(z,x)],rep[sub(z,y)]],hole=rep[t];initial.push({axes,hole,t});
    for(const d of [...axes,hole]){if(occupied.has(d))throw Error('intersecting original native supports');occupied.add(d);}
    for(const d of axes)line(d,t);
  }
  const hosts=[];
  for(const [support,id] of fixed){
    const {axes,hole,t}=initial[support],U=[0,...axes,hole,...axes.map(d=>opp[d]),opp[hole]],seen=new Set(U),templates=[];
    for(let x=1;x<N;x++)if(!seen.has(x)){
      const coset=U.map(u=>add(x,u)),outer=coset.map(p=>rep[p]);
      for(const v of coset){seen.add(v);seen.add(opp[v]);}
      if(outer.some(v=>occupied.has(v)))continue;
      for(const v of axes)for(const a of outer)templates.push([v,a,outer]);
    }
    templates.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const bit=id-1,[v,a,outer]=templates[bit>>2],signA=bit&2?opp[a]:a,signV=bit&1?opp[v]:v;
    const second=[hole,rep[add(hole,a)],rep[sub(hole,a)]],third=[a,rep[add(a,v)],rep[sub(a,v)]],used=new Set([...axes,...second,...third]),short=outer.filter(q=>!used.has(q));
    if(short.length!==4)throw Error('invalid local design');
    const cells=[...axes.map(d=>[d,t]),...second.map(d=>[d,signA]),...third.map(d=>[d,signV]),...short.map(d=>[d,0])].sort((a,b)=>a[0]-b[0]);
    for(const [d,q]of cells)line(d,q);
    hosts.push({support,id,cells,space:cells.map(p=>p[0]),short});
  }
  return {N,n:N,add,sub,rep,opp,D,hosts,initial};
}

export function makeSeedFragments(g,fragment0,minimum=6) {
 const {N,D,add,sub,rep}=g,T=new Int32Array(N),Q=new Uint16Array(28),hulls=[],unique=new Set;
 let stamp=0,count=0;const sizes={};
 function put(points,source) {
   let best=null,w=0;for(const y of points){const q=points.map(x=>sub(x,y)).sort((x,y)=>x-y);
     let cmp=0;if(best)for(let i=0;i<q.length&&!cmp;i++)cmp=q[i]-best[i];
     if(!best||cmp<0){best=q;w=y;}
   }const key=best.join(',');if(unique.has(key))return;unique.add(key);
   hulls.push({P:best,source,normalizing_origin:w});
 }
 put(fragment0,{kind:'original plane'});
 for(const m of g.hosts)put([0,...m.space,...m.space.map(q=>g.opp[q])],{kind:'vector coset',model:[m.support,m.id]});
 for(let d=1;d<N;d++)if(d===rep[d]&&D[d]>=0)for(let b=1;b<N;b++){
  if(d===b||D[d]===add(d,b))continue;stamp++;T[0]=T[d]=T[b]=stamp;Q[0]=0;Q[1]=d;Q[2]=b;let n=3;
  for(let j=1;j<n&&n<28;j++)for(let i=0;i<j&&n<28;i++){
    const p=Q[i],q=Q[j],t=D[sub(p,q)];if(t<0)continue;const z=sub(t,add(p,q));if(T[z]===stamp)continue;T[z]=stamp;Q[n++]=z;
  }if(n>27)return {direct:{seed:[0,d,b],points:Array.from(Q.slice(0,n))},sizes,examined:count+1,hulls:[]};
  count++;sizes[n]=(sizes[n]||0)+1;if(n>=minimum)put(Array.from(Q.slice(0,n)),{kind:'closed seed',points:[0,d,b]});
 }
 hulls.sort((a,b)=>b.P.length-a.P.length);return {hulls,examined:count,sizes};
}

export function growMandatoryFragments(g,fragments) {
  const {N,D,add,sub}=g,index=new Map;
  const noncol=(a,b,c)=>{
    const t=add(a,add(b,c));
    for(const d of [sub(a,b),sub(b,c),sub(c,a)])if(D[d]>=0&&D[d]!==t)return true;
    return false;
  };
  function charts(a,b,c){
    const k=(a,b)=>N*Math.min(a,b)+Math.max(a,b);
    const v=[k(sub(b,a),sub(c,a)),k(sub(a,b),sub(c,b)),k(sub(a,c),sub(b,c))],w=[a,b,c],m=Math.min(...v);
    return [m,w.filter((_,i)=>v[i]===m)];
  }
  const stats={original_fragments:fragments.length,noncollinear_occurrences:0,alignments:0,added_points:0};
  for(let i=0;i<fragments.length;i++){
    const P=fragments[i].P;
    for(let j=2;j<P.length;j++)for(let k=1;k<j;k++)for(let l=0;l<k;l++){
      const a=P[l],b=P[k],c=P[j];if(!noncol(a,b,c))continue;
      const [m,ws]=charts(a,b,c);if(!index.has(m))index.set(m,[]);for(const w of ws)index.get(m).push(i*N+w);
      stats.noncollinear_occurrences++;
    }
  }
  const refined=[];
  for(let i=0;i<fragments.length;i++){
    const P=fragments[i].P.slice(),have=new Set(P),applied=new Set,ops=[];
    for(let j=1;j<P.length&&P.length<28;j++){
      const c=P[j];
      for(let k=0;k<j&&P.length<28;k++){
        const b=P[k],t=D[sub(b,c)];if(t>=0){const z=sub(t,add(b,c));if(!have.has(z)){have.add(z);P.push(z);ops.push({kind:'join',points:[b,c,z]});}}
        for(let l=0;l<k&&P.length<28;l++){
          const a=P[l];if(!noncol(a,b,c))continue;
          const [key,[origin]]=charts(a,b,c);
          for(const candidate of index.get(key)||[]){
            const m=candidate/N|0,w=sub(origin,candidate%N),tag=m*N+w;if(applied.has(tag))continue;applied.add(tag);stats.alignments++;
            const B=fragments[m],added=[];for(const x of B.P){const v=add(x,w);if(have.has(v))continue;have.add(v);P.push(v);added.push(v);if(P.length>=28)break;}
            if(added.length)ops.push({kind:'glue',fragment:m,translate:w,shared:[a,b,c],added});if(P.length>=28)break;
          }
        }
      }
    }
    if(P.length>=28)return {witness:{base:i,operations:ops,points:P},stats};
    stats.added_points+=P.length-fragments[i].P.length;
    refined.push(P.length===fragments[i].P.length?fragments[i]:{P,source:{kind:'refined',base:i,operations:ops}});
  }
  return {witness:null,refined,stats};
}

export function testFixedSecondary(catalogue,originalPlane,id) {
  const fixed=[[27,10],[19,id]],g=sampleNativeData(catalogue,fixed),started=makeSeedFragments(g,originalPlane,5);
  if(started.direct)return {fixed,outcome:'direct 28-point contradiction',certificate:started.direct,examined:started.examined};
  const levels=[started.hulls],rounds=[];
  for(let k=0;k<4;k++){
    const r=growMandatoryFragments(g,levels[k]);rounds.push(r.stats);
    if(r.witness){
      function expand(l,j){const x=levels[l][j];if(x.source.kind!=='refined')return x;return {P:x.P,base:expand(l-1,x.source.base),operations:x.source.operations.map(v=>v.kind==='join'?v:{...v,donor:expand(l-1,v.fragment)})};}
      return {fixed,outcome:'translated noncollinear fragments force 28',examined:started.examined,rounds,certificate:{type:'glue',base:expand(k,r.witness.base),operations:r.witness.operations.map(o=>o.kind==='join'?o:{...o,donor:expand(k,o.fragment)}),points:r.witness.points}};
    }
    if(!r.stats.added_points){return {fixed,outcome:'bounded unresolved',examined:started.examined,generated_fragment_classes:started.hulls.length,primitive_seed_sizes:started.sizes,rounds,reached_fixpoint_for_generated_family:true};}
    levels.push(r.refined);
  }
  return {fixed,outcome:'bounded unresolved',examined:started.examined,generated_fragment_classes:started.hulls.length,primitive_seed_sizes:started.sizes,rounds,reached_fixpoint_for_generated_family:false};
}
