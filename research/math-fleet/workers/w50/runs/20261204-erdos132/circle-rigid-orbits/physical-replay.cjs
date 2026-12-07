function verify() {
  const norm=p=>p[0]*p[0]+p[1]*p[1], dot=(p,q)=>p[0]*q[0]+p[1]*q[1];
  const det=(p,q)=>p[0]*q[1]-p[1]*q[0], dist=(p,q)=>norm([p[0]-q[0],p[1]-q[1]]);
  const tag=p=>p.join(','), half=p=>p[1]>0||(p[1]===0&&p[0]>0)?0:1;
  const ccw=(p,q)=>half(p)-half(q)||-Math.sign(det(p,q));
  let seed=5313189; const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
  const total={models:0,orderedObserverPairs:0,rotationClasses:0,allStarts:0,invalidStarts:0,
    shortValidStarts:0,distinctSixTuples:0,repeatedSixTuples:0,maxFiber:0,maxSites:0,maxCore:0,maxClasses:0,maxSpectrum:0};
  const models=[];
  for(const radius of [325,425,650,725,845,850,1105,1300,1625,1885,2125,2465,32045]) {
    const limit=Math.floor(Math.sqrt(radius)), all=[];
    for(let x=-limit;x<=limit;x++)for(let y=-limit;y<=limit;y++)if(x*x+y*y===radius)all.push([x,y]);
    all.sort(ccw);if(all.length<24)continue;
    for(let trial=0;trial<3;trial++) {
      let B=all.slice();const target=Math.max(24,Math.min(trial===0?80:32,B.length-(trial===2?3:0)));
      while(B.length>target)B.splice(next()%B.length,1);
      const m=B.length,set=new Map(B.map(p=>[tag(p),p]));
      const insert=p=>{if(norm(p)!==radius)set.set(tag(p),p);};
      insert([0,0]);insert([1,0]);insert([2,0]);insert([-2,0]);insert([0,2]);
      for(let i=0;i<4+trial*2;i++)insert([Number(next()%43)-21,Number(next()%39)-19]);
      const A=[...set.values()],n=A.length,labels=new Set([0]);
      for(let i=0;i<n;i++)for(let j=0;j<i;j++)labels.add(dist(A[i],A[j]));
      const L=[...labels].sort((a,b)=>a-b),W=L.length,ranks=new Map(L.map((d,i)=>[d,i]));
      const rr=A.map(p=>B.map(b=>ranks.get(dist(p,b))));
      for(const row of rr){let variation=0;
        for(let i=0;i<m;i++)variation+=Math.abs(row[i]-row[(i+1)%m]);
        if(variation>2*(W-1))throw Error('cyclic variation');}
      const representatives=new Map();let pairs=0;
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&norm(A[i])&&norm(A[j])){
        pairs++;const id=[norm(A[i]),dot(A[i],A[j]),det(A[i],A[j])].join(',');
        if(!representatives.has(id))representatives.set(id,[i,j]);}
      const fibers=new Map(),shortFibers=new Map(),solutions=new Set();
      let starts=0,invalid=0,shortValid=0;
      for(const [i,j] of representatives.values()){
        const p=A[i],q=A[j],xp=rr[i],yq=rr[j];let cost=0,short=0,excluded=0,witness=0;
        for(let a=0;a<m;a++){starts++;const b=(a+1)%m,c=(a+2)%m;
          const changes=[xp[b]-xp[a],yq[b]-yq[a],xp[c]-xp[b],yq[c]-yq[b]];
          const jump=changes.reduce((v,z)=>v+Math.abs(z),0);cost+=jump;
          const low=m*jump<=16*W;short+=Number(low);
          if([a,b,c].some(k=>B[k]===p||B[k]===q)){excluded++;continue;}
          const key=[xp[a],yq[a],...changes].join(','),core=B[a];
          const sol=[B[b],B[c],p,q].flatMap(z=>[dot(core,z),det(core,z)]).join(',');
          if(solutions.has(sol))throw Error('normalized injection');
          solutions.add(sol);fibers.set(key,1+(fibers.get(key)||0));
          if(low){witness++;shortFibers.set(key,1+(shortFibers.get(key)||0));}
        }
        if(cost>8*(W-1)||2*short<m||excluded>6||4*witness<m)throw Error('pair short starts');
        invalid+=excluded;shortValid+=witness;
      }
      const K=representatives.size,s=new Set(A.filter(p=>norm(p)&&norm(p)!==radius).map(norm)).size;
      if(K<s*(s-1)||Number(2*W)<m)throw Error('radial orbit lower bound');
      let max=0,repeated=0;for(const h of fibers.values()){max=Math.max(max,h);if(h>1)repeated++;}
      if(max>4374)throw Error('rigid fiber');
      if(BigInt(m)**5n*BigInt(K)>23380534656n*BigInt(W)**6n)throw Error('global power');
      const cut=BigInt(2*Math.floor(16*W/m)+1);
      if(BigInt(shortFibers.size)>BigInt(W)**2n*cut**4n)throw Error('short code box');
      total.models++;total.orderedObserverPairs+=pairs;total.rotationClasses+=K;
      total.allStarts+=starts;total.invalidStarts+=invalid;total.shortValidStarts+=shortValid;
      total.distinctSixTuples+=fibers.size;total.repeatedSixTuples+=repeated;
      total.maxFiber=Math.max(total.maxFiber,max);total.maxSites=Math.max(total.maxSites,n);
      total.maxCore=Math.max(total.maxCore,m);total.maxClasses=Math.max(total.maxClasses,K);
      total.maxSpectrum=Math.max(total.maxSpectrum,W-1);
      models.push({radiusSquared:radius,trial,n,m,positiveDistances:W-1,outsiderRadii:s,orbitClasses:K,maxFiber:max});
    }
  }
  return {total,models};
}
console.log(JSON.stringify(verify(),null,2));
