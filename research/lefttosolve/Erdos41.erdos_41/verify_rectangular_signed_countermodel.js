'use strict';
function profiles(A){
  let E=[];for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(i!==j)E.push([i,j,A[j]-A[i]]);
  if(new Set(E.map(e=>e[2])).size!==E.length)return null;
  let records=[],total=0;
  for(let mask=1;mask<2**A.length;mask++){
    let labs=[],index=new Map(),lists=[],owner=[],assign=[];
    for(const [i,j,d] of E){let avail=[];for(let k=0;k<A.length;k++)if((mask>>k&1)&&k!==i){let m=A[k]+d;
      if(A.includes(m))throw Error('unexpected Sidon cancellation');if(!index.has(m)){index.set(m,labs.length);labs.push(m);}
      let p=2*index.get(m);avail.push(p,p+1);}
      for(let q=0;q<avail.length/2;q++)lists.push(avail);
    }
    function take(i,used){for(const p of lists[i]){if(used.has(p))continue;used.add(p);
      if(owner[p]===undefined||take(owner[p],used)){owner[p]=i;assign[i]=p;return true;}}return false;}
    for(let i=0;i<lists.length;i++)if(!take(i,new Set()))return null;
    if(new Set(assign).size!==lists.length||!assign.every((v,i)=>lists[i].includes(v)))throw Error('flow');
    records.push({mask,demand:lists.length,slots:labs.length*2});total+=lists.length;
  }return {anchorMasks:records.length,matchedDemand:total,edgeCount:E.length};
}
function six(A){
 let T=new Map();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++){
 const t=A[i]+A[j]+A[k],a=[A[i],A[j],A[k]];
 if(T.has(t)&&T.get(t).every(x=>!a.includes(x)))return [T.get(t),a];T.set(t,a);}return null;
}

function verify(){
  const A=[0,1,3,9,27,38],flow=profiles(A);
  if(!flow||flow.anchorMasks!==63||flow.matchedDemand!==4800)throw Error('matching ledger');
  const F=[0,1,3,9],D=[-35,-29,-27,-26],bins=new Map();
  for(const f of F)for(const d of D){const t=f+d;bins.set(t,(bins.get(t)||0)+1);}
  if(bins.size!==13||bins.get(-26)!==4||[...bins.values()].filter(x=>x===1).length!==12)
    throw Error('crossed rectangle');
  return {command:'node verify_rectangular_signed_countermodel.js',row:A,distinctTripleCollision:six(A),
    allAnchorFlow:flow,allRectangleChoices:String(63n*(2n**30n-1n)),
    fixedRectangle:{anchors:F,offsets:D,inputs:16,distinctLabels:bins.size,exceptionalLabel:-26,
      exceptionalMultiplicity:bins.get(-26),singletonLabels:12}};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
