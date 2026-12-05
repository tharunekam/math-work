export function directAperiodicThreePointWitness(g,members,possible,unknowns) {
 const {add,sub,rep,opp,N,D}=g;
 const has=(d,t)=>!!(possible[(d*N+t)>>3]&(1<<((d*N+t)&7)));
 return unknowns.map(assumption=>{
  const p=new Set([...members,assumption]),joins=[];
  for(let j=1;j<[...p].length;j++){const a=[...p][j];for(let i=0;i<j;i++){const b=[...p][i],t=D[sub(a,b)];if(t<0)continue;const c=sub(t,add(a,b));if(!p.has(c)){p.add(c);joins.push([a,b,c]);}}}
  const l=[...p];
  for(const d of l.flatMap(x=>l.map(y=>sub(x,y))).filter(d=>d&&d===rep[d])){
    const common=l.filter(x=>p.has(sub(x,d)));
    if(common.length>=4)return {assumption,joins,d,common:common.slice(0,4),kind:'four common points'};
    if(common.length===3){const[a,b,c]=common,t=add(add(a,b),c),q=rep[sub(a,b)],axes=common.map((a,i)=>rep[sub(a,common[(i+1)%3])]);
      const bad=axes.find(x=>D[x]>=0&&D[x]!==t||!has(x,t));
      if(bad!==undefined)return {assumption,joins,d,common,forced_sum:t,bad_axis:bad,known_sum:D[bad],mask_allows:has(bad,t),kind:'impossible line sum'};
    }
  }
  return {assumption,joins,unresolved:true};
 });
}
export function projectMarkedExteriors(g, priorPossible, members, byStage, rows) {
 const {sub,add,rep,N}=g,possible=new Uint8Array(priorPossible);
 const signed=(d,t)=>!!(possible[(d*N+t)>>3]&(1<<((d*N+t)&7)));
 const stages=[];
 for(const [stage,exteriors] of byStage) {
  const witnesses=[];
  for(const z of exteriors)for(let i=1;i<members.length;i++)for(let j=0;j<i;j++){
   const a=members[i],b=members[j];if(z===a||z===b) throw Error('point also mandatory');
   const t=add(add(a,b),z),ds=[rep[sub(a,b)],rep[sub(a,z)],rep[sub(b,z)]];
   if(t&&new Set(ds).size!==3||!t&&new Set(ds).size!==1)throw Error('not a valid physical ternary orbit');
   const fresh=[...new Set(ds)].filter(d=>signed(d,t)); if(!fresh.length)continue;
   for(const d of fresh){const k=d*N+t;possible[k>>3]&=~(1<<(k&7));}
   witnesses.push({a,b,exterior:z,t,axes:[...new Set(ds)].sort((a,b)=>a-b),previously_possible_axes:fresh});
  }
  const removed=[];
  rows=rows.map(R=>R.filter(h=>{const bad=h.cells.find(([d,t])=>!signed(d,t));if(bad)removed.push([h.support,h.id,...bad]);return !bad;}));
  stages.push({stage,exteriors,signed_cells:witnesses.reduce((a,r)=>a+r.previously_possible_axes.length,0),newly_forbidden_orbits:witnesses.length,newly_removed_native:removed,remaining:rows.map(R=>R.length),witnesses});
 }
 return {stages,possible};
}
export function propagateKnownExteriors(g, physical, possible, stagedFlags) {
 const {N,sub,add,rep,D}=g,F=physical.length/N;
 const pos=Array.from({length:F},()=>[]);
 for(let i=0;i<physical.length;i++)if(physical[i]===1)pos[Math.floor(i/N)].push(i%N);
 const mark=(a,b)=>Math.min(a,b)*N+Math.max(a,b),index=new Map();
 for(let f=0;f<F;f++)for(const x of pos[f])for(let i=1;i<pos[f].length;i++)for(let j=0;j<i;j++){
  const a=pos[f][i],b=pos[f][j];if(a===x||b===x)continue;const sig=mark(sub(a,x),sub(b,x));let l=index.get(sig);if(!l){l=[];index.set(sig,l);}l.push(N*f+x);
 }
 const out=[],statuses=new Uint8Array(physical),allows=(q,t)=>!!(possible[(N*q+t)>>3]&(1<<((N*q+t)&7)));
 for(const [name,input] of stagedFlags){
  const queue=[],steps=[];
  function exclude(f,x,rule){const k=f*N+x;if(statuses[k]===2)return;if(statuses[k]===1)throw Error('fixed model conflicts in fragment '+f+' point '+x);statuses[k]=2;queue.push(k);steps.push([f,x,rule]);}
  for(const[f,x]of input)exclude(f,x,['input']);
  for(let s=0;s<queue.length;s++){const f=Math.floor(queue[s]/N),x=queue[s]%N,Q=pos[f];
   for(const a of Q){const t=D[sub(a,x)];if(t>=0)exclude(f,sub(t,add(x,a)),['join',f,x,a]);}
   for(let i=1;i<Q.length;i++)for(let j=0;j<i;j++){
    const a=Q[i],b=Q[j],list=index.get(mark(sub(a,x),sub(b,x)));if(!list)continue;
    for(const fi of list){
     const h=Math.floor(fi/N),v=fi%N,w=sub(x,v);
     for(const c of Q){if(c===a||c===b)continue;const t=add(add(a,b),c);
      if([[a,b],[a,c],[b,c]].some(([p,q])=>{const d=rep[sub(p,q)];return D[d]>=0&&D[d]!==t||!allows(d,t);}))
       exclude(h,sub(c,w),['distinct planes',f,x,a,b,c,w]);
     }
    }
   }
  }
  out.push({name,steps});
 }
 return {out,statuses,index_size:index.size};
}
export function verifyPropagatedExteriors(g,physical,possible,initial,stages,rows){
 const {N,add,sub,D,rep}=g,state=new Uint8Array(physical),result=[],pos=Array.from({length:physical.length/N},()=>[]);
 for(let i=0;i<state.length;i++)if(state[i]===1)pos[Math.floor(i/N)].push(i%N);
 const bitmap=new Uint8Array(possible),allows=(d,t)=>!!(possible[(N*d+t)>>3]&(1<<((N*d+t)&7))),has=(d,t)=>!!(bitmap[(d*N+t)>>3]&(1<<((d*N+t)&7)));
 for(let s=0;s<stages.length;s++){const {name,steps}=stages[s],witnesses=[],signedCells=[];
  for(const [f,x,rule]of steps){let ok=false;
   if(rule[0]==='input')ok=f===2&&initial[s].includes(x);
   else if(rule[0]==='join'){const[,h,y,a]=rule,u=D[sub(y,a)];ok=f===h&&state[f*N+y]===2&&state[f*N+a]===1&&u>=0&&x===sub(u,add(y,a));}
   else if(rule[0]==='distinct planes'){const[,h,y,a,b,c,w]=rule,old=q=>state[N*h+q],translated=q=>state[N*f+sub(q,w)];
    const t=add(add(a,b),c),bad=[[a,b],[a,c],[b,c]].some(([u,v])=>{const d=rep[sub(u,v)];return D[d]>=0&&D[d]!==t||!allows(d,t);});
    ok=old(y)===2&&translated(y)===1&&[a,b].every(u=>old(u)===1&&translated(u)===1)&&a!==b&&a!==c&&b!==c&&old(c)===1&&bad&&x===sub(c,w);
   }
   if(!ok||state[f*N+x]!==0)throw Error('invalid physical exclusion '+JSON.stringify([f,x,rule]));state[f*N+x]=2;
   for(let i=1;i<pos[f].length;i++)for(let j=0;j<i;j++){
    const a=pos[f][i],b=pos[f][j],t=add(add(a,b),x),ds=[...new Set([rep[sub(a,b)],rep[sub(a,x)],rep[sub(b,x)]])].sort((a,b)=>a-b),fresh=ds.filter(d=>has(d,t));
    if(!fresh.length)continue;for(const d of fresh){const k=N*d+t;bitmap[k>>3]&=~(1<<(k&7));signedCells.push([d,t]);}
    witnesses.push([f,a,b,x,t,ds,fresh]);
   }
  }
  const removed=[];rows=rows.map(R=>R.filter(h=>{const bad=h.cells.find(([d,t])=>!has(d,t));if(bad)removed.push([h.support,h.id,...bad]);return !bad;}));
  result.push({name,physical:steps.length,orbits:witnesses.length,signed_cells:signedCells.length,witnesses,removed_native:removed,remaining_native:rows.map(R=>R.length)});
 }
 return {state,bitmap,result};
}
