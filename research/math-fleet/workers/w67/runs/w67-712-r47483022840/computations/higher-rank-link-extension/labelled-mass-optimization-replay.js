function replay(){
 const n=10,r=6,S=2916n,fac=720n,all=Array.from({length:n},(_,i)=>i),R=[0,1,2],U=Array.from({length:7},(_,i)=>i);
 function sub(A,k){return k===0?[[]]:k>A.length?[]:A.flatMap((v,i)=>sub(A.slice(i+1),k-1).map(z=>[v,...z]));}
 const factorial=k=>{let p=1n;for(let i=2;i<=k;i++)p*=BigInt(i);return p};
 const terms=[],byPart={},degrees=Array(n).fill(0n);
 function add(reps,tail,num,den){if(!num)return;let a=Array(n).fill(0);for(let [i,s] of reps)a[i]=s;for(let i of tail){if(a[i])throw Error("duplicate");a[i]=1}if(a.reduce((s,x)=>s+x,0)!==r)throw Error("degree");let numerator=fac*S*BigInt(num);if(numerator%BigInt(den))throw Error("noninteger coefficient");let c=numerator/BigInt(den);terms.push({a,c});let key=a.filter(x=>x).sort((a,b)=>b-a).join(",");byPart[key]=(byPart[key]||0n)+c;for(let i of all)degrees[i]+=BigInt(a[i])*c}
 for(let B of sub(all,r))add([],B,1,1);
 let maps2=[{1:[0,1,2],2:[3,4,5]},{0:[0,1,2],2:[3,4,6]},{0:[0,1,5],1:[3,4,6]}];
 // Align equal outside labels in the two maps on each target.
 for(let x of R){let [i,j]=R.filter(y=>y!==x),A=maps2[i][x],B=maps2[j][x],rest=B.filter(z=>!A.includes(z));maps2[j][x]=A.map(z=>B.includes(z)?z:rest.shift())}
 const maps3=[{1:[0,2,3],2:[1,5]},{0:[0,1,2],2:[3,4]},{0:[0,3,5],1:[4,6]}];
 const groups=[[0,1,2],[3,4,5],[6,7,8]];
 const groupOf=i=>groups.find(g=>g.includes(i));
 function typeLists(i,s){
  const g=groupOf(i),others=all.filter(j=>j!==i),lists={};
  if(g&&s<=3){let local=g.indexOf(i),outside=all.filter(j=>!g.includes(j)),maps=(s===2?maps2:maps3)[local],used=new Set();
   for(let j of R.filter(j=>j!==local)){let L=maps[j];lists[g[j]]=L.slice();for(let z of L){if(used.has(z))throw Error("pool overlap");used.add(z)}}
   for(let z of U)lists[outside[z]]=[used.has(z)?z:7];
   if(s===2){for(let z of U)lists[outside[z]]=[z]}
  }else{const q=n-s-1,c=n-1-q;let z=0;for(let t=0;t<q;t++)for(let u=0;u<(t<c?2:1);u++)lists[others[z++]]=[t];if(z!==n-1)throw Error("ordinary map")}
  return lists;
 }
 let singletonSubsets=0,singletonLabelAssignments=0;
 for(let i of all)for(let s=2;s<=4;s++){
  let lists=typeLists(i,s);
  for(let tail of sub(all.filter(j=>j!==i),r-s)){
   singletonSubsets++;let den=tail.reduce((p,j)=>p*lists[j].length,1),good=0;
   function go(t,seen){if(t===tail.length){good++;return}for(let z of lists[tail[t]])if(!seen.includes(z))go(t+1,[...seen,z])}
   go(0,[]);singletonLabelAssignments+=den;
   add([[i,s]],tail,good,den*Number(factorial(s)));
  }
 }
 let mixedLabelAssignments=0;
 for(let g of groups){
  let outside=all.filter(j=>!g.includes(j));
  for(let [i,j] of sub(R,2)){
   let x=3-i-j,P=maps2[i][j],Q=maps2[j][i],C=maps2[i][x],D=maps2[j][x];
   for(let uv of sub(U,2)){let good=0;for(let I of sub(P,2))for(let J of sub(Q,2)){mixedLabelAssignments++;if(uv.every(u=>!I.includes(u)&&!J.includes(u)))good++}add([[g[i],2],[g[j],2]],uv.map(z=>outside[z]),good,81)}
   for(let u of U){let good=0;for(let I of sub(P,2))for(let J of sub(Q,2))for(let z=0;z<3;z++){mixedLabelAssignments++;if(!I.includes(u)&&!J.includes(u)&&u!==C[z]&&u!==D[z])good++}add([[g[i],2],[g[j],2]],[g[x],outside[u]],good,243)}
  }
  add(g.map(i=>[i,2]),[],1,27);
  for(let j of R)for(let i of R.filter(i=>i!==j)){
   let x=3-i-j,P=maps3[j][i],Q=maps2[i][j],L=P.length;
   for(let u=0;u<8;u++){let good=0;for(let I of sub(P,2)){mixedLabelAssignments++;if(u===7||(!I.includes(u)&&!Q.includes(u)))good++}add([[g[i],2],[g[j],3]],[u===7?g[x]:outside[u]],good,27*L*L)}
  }
  add([[g[0],3],[g[1],3]],[],1,729);
 }
 const expected={"1,1,1,1,1,1":151200n*S,"2,1,1,1,1":306000n*S,"3,1,1,1":75600n*S,"4,1,1":9600n*S,"2,2,1,1":6560n*S,"2,2,2":80n*S,"3,2,1":5980n*S/9n,"3,3":80n*S/27n};
 for(let k of Object.keys(expected))if(expected[k]!==byPart[k])throw Error("partition mismatch "+k+" got "+byPart[k]+" expected "+expected[k]);
 const sumC=terms.reduce((s,t)=>s+t.c,0n);
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const reduce=([a,b])=>{let d=gcd(a,b);return [a/d,b/d]};
 const gt=(a,b)=>a[0]*b[1]>b[0]*a[1];
 function value(w){
  const W=w.map(BigInt),pow=W.map(x=>[1n,x,x*x,x*x*x,x**4n]),total=W.reduce((s,x)=>s+x,0n);
  let A=0n;
  for(let {a,c} of terms){let p=c;for(let i=0;i<n;i++)if(a[i])p*=pow[i][a[i]];A+=p}
  let omit=all.slice().sort((i,j)=>w[i]-w[j]||i-j).slice(0,r),om=omit.reduce((p,i)=>p*W[i],1n);
  return [A-fac*S*om,S*(total**6n-W.reduce((s,x)=>s+x**6n,0n))];
 }
 const unif=reduce(value(Array(n).fill(1)));
 if(unif[0]!==1482266n||unif[1]!==2699973n)throw Error("uniform");
 let best=[0n,1n],bestW=[],avgN=0n,D=0n,count=0;
 for(let B of sub(all,r)){let w=all.map(i=>B.includes(i)?344:349),v=value(w);if(D&&D!==v[1])throw Error("denominator");D=v[1];avgN+=v[0];count++;if(gt(v,best)){best=v;bestW=w}}
 const avg=reduce([avgN,D*BigInt(count)]);
 if(avg[0]!==53408688133628446409411n||avg[1]!==97282630521224546608602n)throw Error("average");
 const initialW=bestW.slice(),initial=reduce(best);
 let tested=0,accepted=0;
 // Exact local ascent. No optimality beyond tested moves is claimed.
 for(let step of [16,8,4,2,1])for(let iter=0;iter<8;iter++){
   let next=best,nextW=null;
   for(let i of all)for(let j of all)if(i!==j&&bestW[j]>step){
     let w=bestW.slice();w[i]+=step;w[j]-=step;let v=value(w);tested++;if(gt(v,next)){next=v;nextW=w}
   }
   if(!nextW)break;best=next;bestW=nextW;accepted++;
 }
 const bound=reduce(best);
 if(!gt(bound,avg))throw Error("no improvement");
 const gain=reduce([bound[0]*avg[1]-avg[0]*bound[1],bound[1]*avg[1]]);
 return {status:"passed",scope:"exact arithmetic, not Lean verification",coefficient_scale:String(S),monomials:terms.length,coefficients:Object.fromEntries(Object.entries(byPart).map(([k,v])=>[k,String(v)])),uniform_gradient_scaled:degrees.map(String),uniform_bound:unif.map(String),singletonSubsets,singletonLabelAssignments,mixedLabelAssignments,lightAssignments:count,prior_average:avg.map(String),bestLightWeights:initialW,bestLightBound:initial.map(String),testedTransfers:tested,acceptedTransfers:accepted,weights:bestW,omitted:all.slice().sort((i,j)=>bestW[i]-bestW[j]||i-j).slice(0,r),bound:bound.map(String),gain:gain.map(String),decimal:Number(bound[0])/Number(bound[1])}
}
console.log(JSON.stringify(replay(),null,2));
