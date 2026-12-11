function run(seeds) {
 const check=(v,m)=>{if(!v)throw Error(m)},prod=a=>a.reduce((x,y)=>x*y,1n),sum=a=>a.reduce((x,y)=>x+y,0),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([x,y])=>x*x+y*y,pc=x=>{let k=0;while(x){k++;x&=x-1}return k};
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}, cache=new Map(),factor=p=>{if(cache.has(p))return cache.get(p);check(prime(p)&&p%4===1,"prime");for(let a=1;a*a<p;a+=2){let b=Math.floor(Math.sqrt(p-a*a));if(b*b===p-a*a&&b%2===0){let z=[BigInt(a),BigInt(b)];cache.set(p,z);return z}}throw Error("factor")};
 const conjugate=([x,y])=>[x,-y],val=(n,p)=>{let v=0;while(n%p===0n){v++;n/=p}return[v,n]};
 function one(seed,extra,control){
  let {g,P}=seed,C=seed.C.map(row=>row&&row.slice()),used=new Set([...P.flat(),...C.filter(Boolean).flat()]); const next=(n,start=5)=>{let a=[];for(let p=start;a.length<n;p++)if(p%4===1&&!used.has(p)&&prime(p)){a.push(p);used.add(p)}return a};
  for(let h=0;h<g;h++)if(!C[h])C[h]=next(2);else if(control)C[h].reverse();
  let groups=P.map((row,h)=>[row,C[h],...Array.from({length:extra[h]},()=>next(2,1009))]),rows=[],idx=[],cols=[[1,2],[1,3],[2,3]];
  groups.forEach((gp,h)=>{let [u,v]=cols[h%3],j=6-u-v;idx.push(gp.map(pair=>{let k=rows.length,p={};p[u]=pair[0];p[v]=pair[1];p[j]=next(1,1009)[0];rows.push([p,[u,v]]);return k}))});
  let pp=next(3,1009);rows.push([{1:pp[0],2:pp[1],3:pp[2]},null]);
  let Q=prod(rows.flatMap(([r])=>Object.values(r)).map(BigInt));
  function point(t,a){let z=[1n,0n];rows.forEach(([r,uv],i)=>{for(let j=1;j<=3;j++){let p=r[j],w=uv&&uv[(t>>i)&1]===j?[BigInt(p),0n]:pc(a&j)%2?conjugate(factor(p)):factor(p);z=mul(z,w)}});return z}
  let TA=[],TB=[];for(let t=0;t<2**(rows.length-1);t++){let parity=idx.map(inds=>sum(inds.map(i=>(t>>i)&1))%2);if(parity.every(x=>x===0))TA.push(t);if(parity.every(x=>x===1))TB.push(t)}
  let A=TA.flatMap(t=>[0,1,2,3].map(a=>point(t,a))),B=TB.flatMap(t=>[0,1,2,3].map(a=>point(t,a))),n=A.length,AX=A.map(([x,y])=>[(x-1n)/2n,y/2n]),BX=B.map(([x,y])=>[(-x-1n)/2n,-y/2n]);check(n===B.length&&new Set([...AX,...BX].map(z=>z.join(","))).size===2*n,"disjoint");
  let K=new Set(),K2=new Set(),G=0n,minA=n,minB=n,radius=0n;for(let z of [...A,...B])if(norm(z)>radius)radius=norm(z);check(radius<Q**4n,"subperiod");
  for(let [x,y] of A){let S=new Set();for(let [u,v] of B){let raw=norm([x+u,y+v]);check(raw>0n&&raw%4n===0n,"positive");let d=raw/4n;K.add(d);S.add(d);G=gcd(G,d)}minA=Math.min(minA,S.size)}
  for(let [u,v] of BX){let S=new Set();for(let [x,y] of AX){let d=norm([x-u,y-v]);check(K.has(d),"replay");S.add(d);K2.add(d)}minB=Math.min(minB,S.size)}check(K.size===K2.size,"all replay");
  let R=Array.from({length:2**g},(_,s)=>{let z=[1n,0n],w=[1n,0n];P.forEach((pair,h)=>{let b=(s>>h)&1;z=mul(z,factor(pair[b]));w=mul(w,factor(pair[1-b]))});return norm([z[0]+w[0],z[1]+w[1]])/4n});
  let flip=sum(idx.map(a=>1<<a[0])),anchor=R.map(()=>new Set()),budget=0,weights=0;for(let t of TA){let s=sum(idx.map((a,h)=>((t>>a[0])&1)<<h)),F=prod(groups.flatMap((gp,h)=>gp.slice(1).map((pair,k)=>BigInt(pair[(t>>idx[h][k+1])&1])))),d=Q*F*R[s],z=point(t,0),w=point(t^flip,0);check(d===norm([z[0]+w[0],z[1]+w[1]])/4n&&K.has(d)&&!anchor[s].has(d),"actual anchor");anchor[s].add(d);let b=groups.filter((gp,h)=>gp.slice(1).some((pair,k)=>R[s]%BigInt(pair[1-((t>>idx[h][k+1])&1)])===0n)).length;budget=Math.max(budget,b);weights+=2**(g-b)}
  let pairEnergy=0,nonempty=[],pairs=0;
  for(let s=0;s<R.length;s++)for(let t=s+1;t<R.length;t++){let x=R[s],y=R[t],pred=1;
   groups.forEach((gp,h)=>{let f=0,psum=0,qsum=0,ok=true;for(let [p0,q0] of gp.slice(1)){let p=BigInt(p0),q=BigInt(q0),a,b,c,d;[a,x]=val(x,p);[b,x]=val(x,q);[c,y]=val(y,p);[d,y]=val(y,q);if(a+b!==c+d||Math.abs(a-c)>1){ok=false;continue}if(a!==c){f++;psum+=+(a>c);qsum+=+(c>a)}}let rem=gp.length-1-f,pbit=((s>>h)&1)^(psum%2),qbit=((t>>h)&1)^(qsum%2);if(!ok||pbit!==qbit||(!rem&&pbit))pred=0;else if(rem)pred*=2**(rem-1)});
   if(x!==y)pred=0;let actual=0;for(let d of anchor[s])if(anchor[t].has(d))actual++;check(actual===pred,"intersection prediction");pairs++;pairEnergy+=actual;if(actual)nonempty.push([s,t,actual]);
  }
  let H=new Map();for(let a of anchor)for(let d of a)H.set(d,(H.get(d)||0)+1);let energy=sum([...H.values()].map(v=>v*v));check(energy===TA.length+2*pairEnergy&&H.size*2**g>=weights,"energy and budget");
  let sep=0,trans=0;function scan(h,M,chosen){if(h===g){let cmin=Math.min(...groups.flatMap((gp,j)=>gp.filter((_,k)=>k!==chosen[j]).flat()));sep+=+(BigInt(cmin)>M);trans++;return}groups[h].forEach((pair,i)=>scan(h+1,M*BigInt(Math.max(...pair)),[...chosen,i]))}scan(0,1n,[]);check(!sep,"no separated transversal");
  return {g,extra,control,n,K:K.size,gcd:String(G),supports:new Set([...K].map(d=>gcd(d,Q))).size,minA,minB,rawRadius2:String(radius),Q:String(Q),anchorLabels:H.size,anchorTypes:TA.length,energy,anchorMaxFiber:Math.max(...H.values()),weightedBudgetLower:Math.ceil(weights/2**g),maxChangedGroupBudget:budget,intersectionPairs:pairs,nonemptyIntersections:nonempty,transversals:trans,separatedTransversals:sep,completeEdges:n*n,replayEdges:n*n,groups,rows,residuals:R.map(String)};
 }
 let out=[];for(let seed of seeds){let g=seed.g;for(let ctl of [false,true])out.push(one(seed,Array(g).fill(0),ctl));if(g<=4)for(let ctl of [false,true])out.push(one(seed,g<=3?Array(g).fill(1):[1,1,0,0],ctl))}return out;
}
console.log(JSON.stringify(run([{"g":2,"P":[[53,137],[173,41]],"C":[null,[9697,6673]],"w":[[0,2]],"trial":12,"trials":10000,"tests":40000},{"g":3,"P":[[149,13],[5,61],[97,17]],"C":[null,[9277,1453],null],"w":[[0,2]],"trial":6,"trials":10000,"tests":120000},{"g":4,"P":[[13,269],[233,101],[137,181],[73,41]],"C":[null,[35964697,20263433],[61840657,46566133],[21800833,23372513]],"w":[[0,2],[1,5],[3,11]],"trial":588,"trials":589,"tests":18848},{"g":5,"P":[[41,181],[197,5],[293,157],[257,269],[61,53]],"C":[null,null,[3871345601,10952333377],[12953760641,8849810129],[39651509537,40831516529]],"w":[[0,4],[7,15],[1,17]],"trial":41,"trials":42,"tests":3360}]),null,2));
