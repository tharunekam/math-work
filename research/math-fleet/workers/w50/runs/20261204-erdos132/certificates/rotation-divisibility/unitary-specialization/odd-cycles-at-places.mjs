function residueExperiment() {
  const totals={configurations:0,levels:0,labels:0,oddCycles:0,oddAtMaximum:0,bipartiteMaxima:0,nonbinaryBipartiteMaxima:0,oddLengths:{},missedRare:0};
  const oddExamples=[];
  const mod=(x,p)=>((x%p)+p)%p;
  const order=(x,p)=>{let j=0;while(x%p===0 && x!==0){x/=p;j++;}return x===0?Infinity:j};
  function check(points,p){
    const levels=new Map();
    for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
      const [x,y]=points[i],[a,b]=points[j];
      const dx=x-a,dy=y-b,d=dx*dx+dy*dy,k=Math.min(order(dx,p),order(dy,p));
      const den=p**k,high=den*p;
      if(!levels.has(k))levels.set(k,{labels:new Map(),parents:new Map()});
      const L=levels.get(k),parent=mod(x,den)+','+mod(y,den);
      const ux=Math.floor(mod(x,high)/den),uy=Math.floor(mod(y,high)/den),vx=Math.floor(mod(a,high)/den),vy=Math.floor(mod(b,high)/den);
      const u=ux+p*uy,v=vx+p*vy;
      if(!L.parents.has(parent))L.parents.set(parent,new Set());
      L.parents.get(parent).add(u);L.parents.get(parent).add(v);
      if(!L.labels.has(d))L.labels.set(d,[]);
      L.labels.get(d).push({parent,u,v,dx:dx/den,dy:dy/den});
    }
    totals.configurations++;
    for(const [k,L] of levels){
      totals.levels++;
      const D=Math.max(...L.labels.keys());
      for(const [d,edges] of L.labels){
        totals.labels++;
        const groups=new Map();
        for(const e of edges){
          if(!groups.has(e.parent))groups.set(e.parent,new Map());
          const adj=groups.get(e.parent);
          for(const [x,y] of [[e.u,e.v],[e.v,e.u]]){
            if(!adj.has(x))adj.set(x,new Set());
            adj.get(x).add(y);
          }
        }
        let witness=null;
        for(const adj of groups.values()){
          const bit=new Map(),pred=new Map();
          for(const root of adj.keys()){
            if(bit.has(root))continue;
            const queue=[root];bit.set(root,0);pred.set(root,null);
            for(let idx=0;idx<queue.length&&!witness;idx++){
              const u=queue[idx];
              for(const v of adj.get(u)){
                if(!bit.has(v)){bit.set(v,1-bit.get(u));pred.set(v,u);queue.push(v);continue;}
                if(bit.get(u)!==bit.get(v))continue;
                const left=[],right=[];
                for(let a=u;a!==null;a=pred.get(a))left.push(a);
                for(let a=v;a!==null;a=pred.get(a))right.push(a);
                while(left.length>1&&right.length>1&&left[left.length-2]===right[right.length-2]){left.pop();right.pop();}
                right.pop();
                witness=left.concat(right.reverse());break;
              }
            }
            if(witness)break;
          }
          if(witness)break;
        }
        if(witness){
          const t=witness.length;
          if(t%2!==1||t<3||t>points.length||new Set(witness).size!==t)throw Error('bad odd cycle');
          let sx=0,sy=0;
          const reference=edges[0], unitNorm=mod(reference.dx**2+reference.dy**2,p);
          if(unitNorm===0)throw Error('isotropic unit at inert prime');
          const inverse=Array.from({length:p},(_,i)=>i).find(i=>mod(i*unitNorm,p)===1);
          const rotations=[];
          for(let i=0;i<t;i++){
            const a=witness[i],b=witness[(i+1)%t],dx=mod(b%p-a%p,p),dy=mod(Math.floor(b/p)-Math.floor(a/p),p);
            const rx=mod((dx*reference.dx+dy*reference.dy)*inverse,p),ry=mod((dy*reference.dx-dx*reference.dy)*inverse,p);
            if(mod(rx**2+ry**2,p)!==1)throw Error('cross-label cycle');
            rotations.push([rx,ry]);sx+=rx;sy+=ry;
          }
          if(mod(sx,p)||mod(sy,p))throw Error('nonzero closed-walk residue');
          totals.oddCycles++;totals.oddLengths[t]=(totals.oddLengths[t]||0)+1;
          if(d===D)totals.oddAtMaximum++;
          if(oddExamples.length<3)oddExamples.push({p,k,d,vertices:t,rotations});
        }else if(d===D){
          totals.bipartiteMaxima++;
          if([...L.parents.values()].some(s=>s.size>2))totals.nonbinaryBipartiteMaxima++;
          if(edges.length>points.length){totals.missedRare++;throw Error('bipartite grade maximum abundant');}
        }
      }
    }
  }
  const g=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
  for(let mask=0;mask<2**12;mask++){
    const pts=g.filter((_,i)=>((mask>>i)&1)!==0);
    if(pts.length>=4)for(const p of [3,7])check(pts,p);
  }
  for(const p of [3,7])for(let t=0;t<300;t++){
    const pts=new Map();
    let s=37+t;
    do{s=(s*48271)%2147483647;let x=s%20;s=(s*48271)%2147483647;let y=s%17;pts.set(x+','+y,[x,y]);}while(pts.size<14);
    check([...pts.values()],p);
  }
  return {totals,oddExamples};
}

console.log(JSON.stringify(residueExperiment(), null, 2));
