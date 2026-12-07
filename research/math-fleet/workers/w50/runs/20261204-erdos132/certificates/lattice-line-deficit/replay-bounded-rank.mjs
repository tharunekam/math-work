import { pathToFileURL } from "node:url";

export function run(inspect=()=>{}) {
  // Coordinates are exact pairs a+b*sqrt(2). Each coefficient in this finite test
  // is an integer far below the exact integer limit of a JavaScript Number.
  const add=(x,y)=>x.map((v,i)=>v+y[i]);
  const sub=(x,y)=>x.map((v,i)=>v-y[i]);
  const mul=(x,y)=>[x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
  const scaled=(s,x)=>x.map(v=>s*v);
  const zero=[0,0], key=x=>x.join(","), same=(a,b)=>key(a)===key(b);
  const positive=([a,b])=>b===0?a>0:(a===0?b>0:(Math.sign(a)===Math.sign(b)?a>0:(a*a>2*b*b?a>0:b>0)));
  const sq=x=>mul(x,x);
  const check=(test,msg)=>{if(!test)throw new Error(msg)};
  const incr=(map,k)=>map.set(k,(map.get(k)||0)+1);
  const stats={cases:0,sites:0,components:0,parts:0,folded:0,unfoldedMixed:0,
    equalHeightRepPairs:0,unlikeHeightRepPairs:0,orderedRowCoincidences:0,
    interPartOldEdges:0,internalOldEdges:0,offsetClasses:0,nonproperCases:0,
    maxFactorReconstructions:0,maxObservedH:0};
  let state=1729;const draw=n=>{state=(1664525*state+1013904223)>>>0;return state%n};
  for(let trial=0;trial<180;trial++) {
    const lattice=trial%3;
    const steps=lattice===0?[[1,0],[0,1]]:lattice===1?[[2,0],[3,0]]:[[1,1],[1,-1]];
    const evaluate=w=>add(scaled(w[0],steps[0]),scaled(w[1],steps[1]));
    const width=w=>Math.max(...w.map(Math.abs));
    const M=3+trial%3, B=new Map();
    for(let i=-M;i<=M;i++) for(let j=-M;j<=M;j++) {
      if((j===0&&i>=-1)||draw(7)===0) B.set(key(evaluate([i,j])),[i,j]);
    }
    const marks=[...B.values()].map(w=>({x:evaluate(w),w}));
    const diffs=new Map(),sums=new Map(),old=new Map();
    for(const a of marks) for(const b of marks) {
      const d=sub(a.x,b.x);diffs.set(key(d),sub(a.w,b.w));
      sums.set(key(add(a.x,b.x)),add(a.w,b.w));
      if(positive(d)) old.set(key(sq(d)),{d,w:sub(a.w,b.w)});
    }
    const seen=new Set(),sites=[];
    const insert=(x,h)=>{const l=key(x)+":"+h;if(!seen.has(l)){seen.add(l);sites.push({x,h})}};
    for(const a of marks) insert(a.x,0);
    const shift=[17,5];
    for(let i=0;i<20;i++) {
      const b=marks[draw(marks.length)];
      insert(add(scaled(i%2===0?1:-1,shift),b.x),[4,-4,8,0][i%4]);
      if(i<10) insert(b.x,[3,-3,4,5][i%4]);
    }
    insert([3,0],4);insert([0,0],4);insert([0,0],3);insert([0,0],5);
    const n=sites.length;const partFor=Array(n).fill(-1),compFor=Array(n).fill(-1),sign=[],word=[];
    const parts=[],reps=[];
    const coordEdge=(s,v)=> {
      if(Math.abs(s.h)!==Math.abs(v.h))return null;
      const d=diffs.get(key(sub(v.x,s.x))),t=sums.get(key(add(v.x,s.x)));
      if(d&&(!t||(trial+sites.indexOf(v))%2===0))return [1,d];
      if(t)return [-1,t];
      return null;
    };
    for(let start=0;start<n;start++) {
      if(compFor[start]>=0)continue;
      const c=reps.length;reps.push(start);const vertices=[start];
      compFor[start]=c;sign[start]=1;word[start]=zero;
      for(let head=0;head<vertices.length;head++){
        const i=vertices[head];for(let k=0;k<n;k++) {
          if(compFor[k]>=0)continue;
          const edge=coordEdge(sites[i],sites[k]);if(!edge)continue;
          vertices.push(k);compFor[k]=c;sign[k]=edge[0]*sign[i];
          word[k]=add(scaled(edge[0],word[i]),edge[1]);
          check(width(word[k])<=2*n*M,"tree word width");
          check(same(add(scaled(sign[k],sites[start].x),evaluate(word[k])),sites[k].x),"tree point representation");
        }
      }
      let twice=null;
      for(const i of vertices) for(const k of vertices) {
        if(sites[i].h!==sites[k].h||sign[i]!==1||sign[k]!==-1)continue;
        const delta=sub(sites[i].x,sites[k].x), w=diffs.get(key(delta));
        if(!w||same(delta,zero))continue;
        twice=add(sub(w,word[i]),word[k]);
        check(width(twice)<=(4*n+2)*M&&same(evaluate(twice),scaled(2,sites[start].x)),"folding");
      }
      if(twice)stats.folded++;
      else if(vertices.some(i=>sign[i]<0))stats.unfoldedMixed++;
      const local=new Map();
      for(const i of vertices) {
        const sg=twice?1:sign[i], h=sites[i].h, pid=sg+":"+h;
        if(!local.has(pid)){local.set(pid,parts.length);parts.push({base:scaled(sg,sites[start].x), h,count:0});}
        const id=local.get(pid);partFor[i]=id;parts[id].count++;
        if(twice&&sign[i]<0)word[i]=sub(word[i],twice);
        check(width(word[i])<=(6*n+2)*M&&same(add(parts[id].base,evaluate(word[i])),sites[i].x),"part representation");
      }
      check(local.size<=4,"four parts");
    }
    let H=2;
    for(let ii=0;ii<reps.length;ii++) for(let kk=0;kk<ii;kk++){
      const s=sites[reps[ii]],t=sites[reps[kk]];
      const off=t.h*t.h-s.h*s.h, factors=new Set();
      let matches=0;
      for(const b of marks)for(const c of marks){
        const u=sub(b.x,s.x),v=sub(c.x,t.x);
        if(!same(sub(sq(u),sq(v)),[off,0]))continue;
        check(off!==0,"same-height representatives must have disjoint rows");
        const f=sub(u,v),g=add(u,v);
        check(same(mul(f,g),[off,0]),"row product");
        check(same(add(f,g),scaled(2,u))&&same(sub(g,f),scaled(2,v)),"row recovery");
        factors.add(key(f)+":"+key(g));matches++;
      }
      check(factors.size===matches,"one factorization per indexed coincidence");
      if(off===0)stats.equalHeightRepPairs++;else stats.unlikeHeightRepPairs++;
      stats.orderedRowCoincidences+=matches;H=Math.max(H,matches);
    }
    const pairGroups=new Map(), globalLengths=new Map(),freqOld=new Set();
    for(let i=0;i<n;i++)for(let k=i+1;k<n;k++) {
      const u=sites[i],v=sites[k],delta=sub(v.x,u.x);
      const d2=key(add(sq(delta),[(v.h-u.h)**2,0]));incr(globalLengths,d2);
      const a=old.get(d2);if(!a)continue;
      if(u.h===v.h){check(partFor[i]===partFor[k],"old horizontal edge escaped its part");stats.internalOldEdges++;continue;}
      stats.interPartOldEdges++;
      const forward=partFor[i]<partFor[k],lo=forward?i:k,hi=forward?k:i;
      const pi=partFor[lo],pj=partFor[hi], tag=pi+":"+pj;
      if(!pairGroups.has(tag))pairGroups.set(tag,{pi,pj,offsets:new Map(),factors:new Set()});
      const G=pairGroups.get(tag),z=sub(sites[hi].x,sites[lo].x),zw=sub(word[hi],word[lo]);
      const t=sub(parts[pj].base,parts[pi].base);
      check(same(z,add(t,evaluate(zw))),"offset word");
      const f=sub(a.d,z),g=add(a.d,z);
      check(same(mul(f,g),[(sites[hi].h-sites[lo].h)**2,0]),"offset factor product");
      const fw=sub(a.w,zw),gw=add(a.w,zw);
      check(Math.max(width(fw),width(gw))<=32*(n+1)*(M+1),"common coefficient width");
      check(same(f,sub(evaluate(fw),t))&&same(g,add(evaluate(gw),t)),"two translated factor boxes");
      G.factors.add(key(f)+":"+key(g));incr(G.offsets,key(z));
    }
    for(const G of pairGroups.values()){
      check(G.factors.size===G.offsets.size,"factor recovery by signed offset");
      for(const count of G.offsets.values())check(count<=Math.min(parts[G.pi].count,parts[G.pj].count),"per-offset matching");
      stats.offsetClasses+=G.offsets.size;
      stats.maxFactorReconstructions=Math.max(stats.maxFactorReconstructions,G.factors.size);
      H=Math.max(H,G.offsets.size);
    }
    const R=[...globalLengths.values()].filter(count=>count<=n).length;
    for(const d of old.keys()) if(globalLengths.get(d)>n) freqOld.add(d);
    const P=freqOld.size, g=reps.length, s=parts.length, j=marks.length,Z=globalLengths.size+1;
    check(j*j*g<=Z*(2*j+H*(g-1)),"energy");
    check(P<=Math.max(H*s,Math.sqrt(H*n)),"deficit");
    check(R>=j-1-4*Math.sqrt(H*n),"final inequality");
    inspect({sites,parts,partFor,word,evaluate,width,M,n,add,sub,mul,scaled,sq,same,key,check});
    stats.cases++;stats.sites+=n;stats.parts+=s;stats.components+=g;
    stats.maxObservedH=Math.max(stats.maxObservedH,H);
    if(lattice===1)stats.nonproperCases++;
  }
  check(stats.folded>0&&stats.unfoldedMixed>0&&stats.interPartOldEdges>0,"coverage of both component branches");
  return stats;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(run(), null, 2));
}
