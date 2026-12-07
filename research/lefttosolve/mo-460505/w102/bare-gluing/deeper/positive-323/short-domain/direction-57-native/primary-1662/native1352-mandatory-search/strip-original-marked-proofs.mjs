export function stripOriginalMarkedProofs({flags,absolute,original,packets},codec) {
  const N=2187, F=3481;
  const add=(a,b)=>{let q=0;for(let w=1;w<N;w*=3){q+=((a%3+b%3)%3)*w;a=Math.floor(a/3);b=Math.floor(b/3);}return q;};
  const neg=Array.from({length:N},(_,i)=>add(i,i));
  const rep=x=>Math.min(x,neg[x]),sub=(a,b)=>add(a,neg[b]),axis=(a,b)=>rep(sub(a,b));
  const arms=(d,t)=>[rep(d),rep(add(d,t)),rep(sub(d,t))];
  const canonical=(d,t)=>N*Math.min(...arms(d,t))+t;
  const originalSigned=new Map([[1,0]]);
  for(const triple of original.specification){
    const points=triple.map((a,i)=>3*original.rows[a].reduce((x,y)=>x*3+y,0)+(original.phases[a]+Number(i===2))%3);
    const t=points.reduce(add,0);for(let i=0;i<3;i++)originalSigned.set(axis(points[i],points[(i+1)%3]),t);
  }
  if(originalSigned.size!==109)throw Error('original catalogue size');
  const inside=(f,x,temp)=>flags[f*N+x]===1||temp.has(f*N+x);
  const outside=(f,x)=>flags[f*N+x]===2;
  const point=x=>Number.isInteger(x)&&x>=0&&x<N;
  function checkTrace(trace,permitted=null){
    const added=new Set(),chosen=new Set(),totals=new Map(originalSigned);
    const set=(d,t)=>{for(const a of arms(d,t)){if(totals.has(a)&&totals.get(a)!==t)return false;totals.set(a,t);}return true;};
    function known(d,t){
      if(totals.has(d))return totals.get(d)===t;
      const c=canonical(d,t);if(permitted&&!permitted.has(c))return false;
      chosen.add(c);return set(d,t);
    }
    let finished=false;
    for(const step of trace){
      if(finished)return null;
      const [what,...r]=step;
      if(what==='join'){
        const [f,x,y,z]=r;if(!point(x)||!point(y)||!point(z)||new Set([x,y,z]).size!==3||!inside(f,x,added)||!inside(f,y,added))return null;
        if(!known(axis(x,y),add(add(x,y),z)))return null;added.add(f*N+z);continue;
      }
      if(what==='outside'){if(!inside(r[0],r[1],added)||!outside(r[0],r[1]))return null;finished=true;continue;}
      if(what==='capacity'){if(new Set(r[1]).size<28||r[1].some(x=>!inside(r[0],x,added)))return null;finished=true;continue;}
      const [p,q,w,side,u,common,...args]=r;if(p<0||q<0||p>=F||q>=F||!point(w)||!point(u)||new Set(common).size!==common.length)return null;
      if(side===0?(!inside(p,u,added)||!outside(q,add(u,w))):side===1?(!inside(q,u,added)||!outside(p,sub(u,w))):true)return null;
      if(common.some(x=>!inside(p,x,added)||!inside(q,add(x,w),added)))return null;
      if(what==='cross_four'){if(common.length<4)return null;finished=true;continue;}
      if(common.length!==3)return null;const [x,y,z]=common,t=add(add(x,y),z),a=[...new Set([axis(x,y),axis(y,z),axis(z,x)])].sort((a,b)=>a-b);
      if(what==='cross_line'){if(JSON.stringify(args[0])!==JSON.stringify(a)||args[1]!==t||!a.every(d=>set(d,t)))return null;continue;}
      if(what==='cross_negative'){
        const [d,v]=args;if(v!==t||!a.includes(d))return null;const k=d*N+t;if(!((absolute[k>>>3]>>(k%8))&1))return null;
      }else if(what==='cross_physical'){
        const [d,v,h,i,j,k]=args;if(v!==t||!a.includes(d)||axis(i,j)!==d||i===j||!inside(h,i,added)||!inside(h,j,added)||!outside(h,k)||add(add(i,j),k)!==t)return null;
      }else return null;
      finished=true;
    }
    return finished?[...chosen].sort((a,b)=>a-b):null;
  }
  function backward(trace){
    const need=new Set(),used=[];
    const pos=(f,x)=>{if(flags[f*N+x]!==1)need.add(f*N+x)};
    for(const step of trace.slice().reverse()){
      const [k,...r]=step;
      if(k==='join'){const [f,x,y,z]=r;if(!need.has(f*N+z))continue;need.delete(f*N+z);pos(f,x);pos(f,y);}
      else if(k==='outside')pos(r[0],r[1]);
      else if(k==='capacity')r[1].forEach(x=>pos(r[0],x));
      else {const [p,q,w,side,u,common]=r;pos(side===0?p:q,u);for(const x of common){pos(p,x);pos(q,add(x,w));}if(k==='cross_physical'){const [d,t,f,x,y,z]=r.slice(6);pos(f,x);pos(f,y);}}
      used.push(step);
    }
    return used.reverse();
  }
  const unique=new Map();let candidates=0,successes=0;
  for(const packet of packets)for(const [id,r] of packet.rows){
    let trace=r.proof?.trace;
    if(r.direct&&['exterior','capacity'].includes(r.direct.kind)){const v=r.direct,f=v.fragment;trace=v.joins.map(([x,y,d,t,z])=>['join',f,x,y,z]);trace.push(v.kind==='exterior'?['outside',f,v.outside]:['capacity',f,v.points]);}
    if(!trace)continue;candidates++;
    trace=backward(trace);const signed=checkTrace(trace);if(!signed)continue;
    if(!signed.length)throw Error('independent review required for an empty signed obstruction');
    const replay=checkTrace(trace,new Set(signed));if(JSON.stringify(replay)!==JSON.stringify(signed))throw Error('replay mismatch');
    const name=signed.join(','),old=unique.get(name);if(!old||trace.length<old.trace.length)unique.set(name,{signed,trace,from:[packet.required,id]});successes++;
  }
  const rows=[...unique.values()].sort((a,b)=>a.signed.length-b.signed.length||a.signed.join(',').localeCompare(b.signed.join(',')));const minimal=[];
  for(const rec of rows)if(!minimal.some(p=>p.signed.every(v=>rec.signed.includes(v))))minimal.push(rec);
  return {scope:'Counterexamples to simultaneous signed assumptions on bare rooted specimen 323. No chosen native host is required.',candidates,successful_traces:successes,distinct:unique.size,proofs:minimal};
}
