import {verifyPhysicalStatusPath} from '../double-projection/refined-native/verify-physical-status-path.mjs';

function tracePass(g,{K,flags,positive,hosts,extra,classFlags=false,only=null,allowed=null}) {
 const {N,F,add,sub,opp,rep}=g,V=F*N,T=g.D.slice(),H=[];for(const h of hosts){const cells=new Set([0]);for(const[a,t]of h){if(T[a]>=0&&T[a]!==t)throw Error('signed host conflict');T[a]=T[opp[a]]=t;cells.add(a);cells.add(opp[a]);}H.push(cells);}
 for(const[a,t]of extra){if(T[a]>=0&&T[a]!==t)throw Error('extra signed conflict');T[a]=T[opp[a]]=t;}
 let kind=0,pencil=null,ownerGroup=null;const forest=[];
 const p=new Uint32Array(V);for(let i=0;i<V;i++)p[i]=i;function root(i){while(i!==p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 function join(i,j){let a=root(K[i]),b=root(K[j]);if(a!==b){if(allowed&&allowed[K[i]])forest.push({cells:[i,j],kind,pencil,owners:ownerGroup});if(a<b)p[b]=a;else p[a]=b;}}
 const X=positive??Array.from({length:F},(_,f)=>{const pts=[];if(f!==2)for(let x=0;x<N;x++)if(flags[f*N+x]===1)pts.push(x);return pts;}),pairs=Array.from({length:N},()=>[]);
 for(let f=0;f<F;f++)if(f!==2)for(const x of X[f])for(const y of X[f])if(x!==y)pairs[sub(y,x)].push(N*f+x);
 const observed=new Set();for(let d=1;d<N;d++){if(rep[d]!==d||T[d]<0)continue;const t=T[d],least=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d,id=least*N+t;if(only&&!only.has(least))continue;if(observed.has(id))continue;observed.add(id);
 pencil=[d,t];const L=[0,d,sub(t,d)],on=new Set(L),u=Uint16Array.from({length:N},(_,x)=>x);function rt(i){while(i!==u[i]){u[i]=u[u[i]];i=u[i];}return i;}function link(i,j){let a=rt(i),b=rt(j);if(a===b)return false;u[b]=a;return true;}
 for(const l of L)for(let x=0;x<N;x++)if(!on.has(x)&&T[sub(l,x)]>=0){const z=sub(T[sub(l,x)],add(l,x));if(on.has(z))throw Error('degenerate');link(x,z);}
 const owners=[],seen=new Set();for(let i=1;i<3;i++)for(let j=0;j<i;j++)for(const c of pairs[sub(L[i],L[j])]){const f=Math.floor(c/N),w=sub(L[j],c%N),k=N*f+w;if(seen.has(k))continue;seen.add(k);const outside=X[f].map(x=>add(x,w)).filter(x=>!on.has(x));for(const z of outside)link(z,outside[0]);owners.push([f,w,outside[0]]);}
 for(const h of H)if(h.has(d)){const outside=[...h].filter(x=>!on.has(x));for(const z of outside)link(z,outside[0]);}
 let blocks;for(;;){const groups=new Map();for(let a=0;a<N;a++)if(!on.has(a)){let r=rt(a);if(!groups.has(r))groups.set(r,[]);groups.get(r).push(a);}blocks=[...groups.values()].filter(q=>q.length>1);let changed=false;
 for(const q of blocks){if(q.length>24)return{failure:'capacity',pencil:[d,t],length:q.length};for(let i=1;i<q.length;i++)for(let j=0;j<i;j++){const x=q[i],y=q[j],s=T[sub(x,y)];if(s>=0){const z=sub(s,add(x,y));if(!on.has(z)&&link(x,z))changed=true;}}}if(!changed)break;}
 for(const group of owners){const [f,w,y]=group;kind=1;ownerGroup=[group];const k=f*N;for(const q of blocks){const a=k+sub(q[0],w);for(let j=1;j<q.length;j++)join(a,k+sub(q[j],w));}}
 const same=new Map();for(const o of owners){const c=rt(o[2]);if(!same.has(c))same.set(c,o);else{const [f,w]=same.get(c),[h,v]=o;kind=2;ownerGroup=[same.get(c),o];for(let z=0;z<N;z++)join(N*f+sub(z,w),N*h+sub(z,v));}}
 for(let i=1;i<owners.length;i++)for(let j=0;j<i;j++){const[f,w,x]=owners[i],[h,v,y]=owners[j];if(rt(x)!==rt(y)){kind=3;ownerGroup=[owners[i],owners[j]];join(N*f+sub(y,w),N*h+sub(x,v));}}
 }
 const states=new Uint8Array(V);if(classFlags){for(let i=0;i<V;i++)if(flags[i])states[root(i)]|=flags[i];}else{for(let i=0;i<V;i++)if(flags[i])states[root(K[i])]|=flags[i];}
 const bad=states.indexOf(3);if(bad<0)return null;
 if(allowed)return {forest};
 const region=new Uint8Array(V);let positiveEndpoint=-1,exterior=-1;
 for(let i=0;i<V;i++)if(root(K[i])===bad){region[K[i]]=1;if(flags[i]===1&&positiveEndpoint<0)positiveEndpoint=i;if(flags[i]===2&&exterior<0)exterior=i;}
 if(positiveEndpoint<0||exterior<0)throw Error('no opposed physical endpoints');
 return {positive:positiveEndpoint,exterior,region};
}

function findComponent({N,add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts,requiredPencil,requiredPair}) {
  const F=flags.length/N,T=Int16Array.from(native),hosts=[];
  for(const table of [primary,secondary,...additionalHosts]){
    const host=new Set([0]);
    for(const[d,t]of table){
      if(T[d]>=0&&T[d]!==t)throw Error('mismatched actual host signs');
      T[d]=T[opp[d]]=t;host.add(d);host.add(opp[d]);
    }
    if(host.size!==27)throw Error('invalid full host');
    hosts.push(host);
  }
  for(const[d,t]of extra){if(T[d]>=0&&T[d]!==t)throw Error('conflicting positive antecedent');T[d]=T[opp[d]]=t;}
  const X=Array.from({length:F},()=>[]),pairs=Array.from({length:N},()=>[]);
  for(let f=0;f<F;f++){
    for(let x=0;x<N;x++)if(flags[N*f+x]===1)X[f].push(x);
    for(const x of X[f])for(const y of X[f])if(x!==y)pairs[sub(y,x)].push(f*N+x);
  }
  const lineTypes=new Map();
  for(let d=1;d<N;d++)if(rep[d]===d&&T[d]>=0){
    const t=T[d],least=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d;
    lineTypes.set(least*N+t,[least,t]);
  }
  let best=0,work=0;
  for(const[d,t]of lineTypes.values()){
    if(d!==requiredPencil)continue;work++;const L=[0,d,sub(t,d)],on=new Set(L),pa=new Int16Array(N).fill(-1),events=[];
    let overflow=-1;
    function root(x){let r=x;while(pa[r]>=0)r=pa[r];while(x!==r){const y=pa[x];pa[x]=r;x=y;}return r;}
    function link(x,y,rule,data){
      if(on.has(x)||on.has(y))throw Error('off-line pencil endpoints');
      let i=root(x),j=root(y);if(i===j)return;
      if(pa[i]>pa[j])[i,j]=[j,i];pa[i]+=pa[j];pa[j]=i;
      events.push([x,y,rule,...data]);best=Math.max(best,-pa[i]);
      if(-pa[i]>24)overflow=i;
    }
    function result(){
      const r=root(requiredPair[0]),points=[];for(let i=0;i<N;i++)if(root(i)===r)points.push(i);
      return {reason:'component',required_pair:requiredPair,pencil:[d,t],line:L,points,events:events.filter(([x])=>root(x)===r),examined_pencils:work};
    }
    for(const l of L)for(let x=0;x<N;x++)if(!on.has(x)){
      const s=T[sub(x,l)];if(s<0)continue;
      const z=sub(s,add(x,l));if(on.has(z))throw Error('degenerate incidence line intersecting pencil twice');
      link(x,z,0,[l]);
    }
    const seen=new Set();
    for(let j=1;j<L.length;j++)for(let k=0;k<j;k++){
      const a=L[k],b=L[j];
      for(const cell of pairs[sub(b,a)]){
        const f=cell/N|0,w=sub(a,cell%N),key=f*N+w;
        if(seen.has(key))continue;seen.add(key);
        const off=X[f].map(z=>add(z,w)).filter(z=>!on.has(z));
        for(let n=1;n<off.length;n++){link(off[0],off[n],1,[f,w,a,b]);}
      }
    }
    for(let h=0;h<hosts.length;h++)if(L.every(z=>hosts[h].has(z))){
      const off=[...hosts[h]].filter(z=>!on.has(z));
      for(let j=1;j<off.length;j++){link(off[0],off[j],2,[h]);}
    }
    for(;;){
      const available=new Map();
      for(let x=0;x<N;x++)if(!on.has(x)&&pa[root(x)] < -1){const i=root(x);if(!available.has(i))available.set(i,[]);available.get(i).push(x);}
      const prev=events.length;
      for(const pts of available.values())for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++){
        const x=pts[i],y=pts[j],s=T[sub(x,y)];
        if(s<0)continue;const z=sub(s,add(x,y));if(on.has(z))continue;
        link(x,z,3,[y]);
      }
      if(prev===events.length)break;
    }
    if(root(requiredPair[0])===root(requiredPair[1]))return result();
  }
  return {reason:'bounded',examined_pencils:work,max_pencil_component:best};
}

export function extractPencilStatus(g,{K,flags,first,second,extra,only}){
 const args={K,flags,hosts:[first,second],extra,only};
 const marked=tracePass(g,args);if(!marked||!marked.region)throw Error('no positive/exterior conflict in requested pencil wave');
 const all=tracePass(g,{...args,allowed:marked.region}),adj=new Map();
 for(const e of all.forest){const a=K[e.cells[0]],b=K[e.cells[1]];for(const [x,y]of[[a,b],[b,a]]){if(!adj.has(x))adj.set(x,[]);adj.get(x).push([y,e]);}}
 const start=K[marked.positive],target=K[marked.exterior],seen=new Map([[start,null]]),queue=[start];
 for(let i=0;i<queue.length&&!seen.has(target);i++){const u=queue[i];for(const [v,e]of adj.get(u)||[])if(!seen.has(v)){seen.set(v,[u,e]);queue.push(v);}}
 if(!seen.has(target))throw Error('trace forest does not connect the signed endpoints');
 const edges=[];for(let c=target;c!==start;){const [old,e]=seen.get(c);edges.push(e);c=old;}edges.reverse();
 for(const e of edges){const [f,w,q]=e.owners[0];let pair=null;
  if(e.kind===1)pair=e.cells.map(z=>g.add(z%g.N,w));else if(e.kind===2)pair=[q,e.owners[1][2]];
  if(pair){const witness=findComponent({...g,native:g.D,flags,primary:first,secondary:second,additionalHosts:[],extra,requiredPencil:e.pencil[0],requiredPair:pair});if(witness.reason!=='component')throw Error('failed to recover required physical pencil component');e.component=witness;}}
 const proof={failure:'status',known_positive:marked.positive,known_exterior:marked.exterior,edges};
 proof.verified=verifyPhysicalStatusPath(g,{K,flags,first,second,extra,proof});return proof;
}
