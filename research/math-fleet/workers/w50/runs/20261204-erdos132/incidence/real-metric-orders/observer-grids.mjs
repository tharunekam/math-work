function diamondRationalGrid(){
 const profiles=[];for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=0;k<3;k++)for(let l=k;l<3;l++){
  const a=+(i===1)+(j===1)-(k===1)-(l===1),b=+(i===2)+(j===2)-(k===2)-(l===2);if(a||b)profiles.push([i,j,k,l,a,b,(i===j?1:2)*(k===l?1:2)]);
 }
 let valid=0,enhanced=0,checked=0;const results=new Set();
 for(let d=1;d<=8;d++)for(let b=1;b<=4;b++)for(let c=b+1;c<=4;c++){
  const v=[0,b,c],groups=new Map();
  for(const [i,j,k,l,A,B,w] of profiles)if(A*b+B*c===d){
    const r=(v[i]-v[j])**2+3*(v[k]-v[l])**2+9*d*d-6*d*(v[i]+v[j]);
    if(r<=0||r+12*d*c>=36*d*d||v.some(z=>r+12*d*z===12*d*d))continue;
    groups.set(r,(groups.get(r)||0)+w);valid++;
  }checked++;for(const [r,w] of groups)if(w>=6){enhanced++;if(b!==d||c!==2*d||3*r!==12*d*d)throw Error('new palette');results.add(w)}
 }
 const by=new Map();for(const q of profiles){const k=q.slice(4,6).join(',');if(!by.has(k))by.set(k,[]);by.get(k).push(q)}
 const richParallel=[];for(const [k,items] of by){if(items.reduce((s,p)=>s+p[6],0)<6)continue;richParallel.push(k)}
 return {gridTriples:checked,admittedProfiles:valid,largeGridInstances:enhanced,largeCapacities:[...results],multiProfileDifferencesBeforeOrdering:richParallel}
}

function triangleObserverGrid() {
  const shapes=[[1,1],[1,3],[3,1]];
  const summary=[];
  for(const [R,T] of shapes) {
    const det=T*(4*R-T), constant=T*R*R;
    const ps=[];
    for(const i of [0,1]) for(const j of [0,1]) for(const k of [0,1]) {
      const a=i-j,b=i-k;
      ps.push({i,j,k,lin:T*R*(a+b)-det*i, quad:R*(a*a+b*b)-(2*R-T)*a*b});
    }
    let rich=new Set(), valid=0, identical=0;
    for(const p of ps){
      identical=Math.max(identical,ps.filter(q=>q.lin===p.lin&&q.quad===p.quad).length);
      for(const q of ps){
        let m=q.lin-p.lin,d=p.quad-q.quad;
        if(d<0){d=-d;m=-m}
        if(d<=0||m<=0)continue;
        const den=det*d*d,lo=constant*d*d+p.lin*m*d+p.quad*m*m,hi=lo+det*m*d;
        if(lo<=0||hi>=3*den||lo===den||hi===den)continue;
        const count=ps.filter(s=>d*(s.lin-p.lin)+m*(s.quad-p.quad)===0).length;
        valid++;
        if(count>=4){
          if(R!==1||T!==1||3*lo!==den||![4*den,7*den].includes(3*hi))throw Error('unexpected observer spectrum');
          rich.add([3*lo/den,3*hi/den,count].join(','));
        }
      }
    }
    if(identical>=4)throw Error('identical polynomial multiplicity');
    summary.push({equalSquaredSides:R,oppositeSquaredSide:T,largestIdenticalFamily:identical,positiveAdmissibleOrderedPairs:valid,richRadiiTimesThree:[...rich].sort()})
  }return summary
}

console.log(JSON.stringify({ diamond: diamondRationalGrid(), triangles: triangleObserverGrid() }, null, 2));
