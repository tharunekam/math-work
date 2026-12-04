function verifyNearC5(){
 const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136],a=[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1];
 const adjacent=(u,v)=>!!(nb[u]&(1<<v)),bit=v=>1<<v,vs=Array.from({length:16},(_,i)=>i);
 const mask=vs=>vs.reduce((m,i)=>m|bit(i),0),sum=(w,m)=>w.reduce((t,x,i)=>t+((m&bit(i))?x:0n),0n);
 const check=(b,s)=>{if(!b)throw Error(s);};
 const cycles=[];
 for(let n=0;n<16;n++){const rec=(p)=>{if(p.length===5){if(p[1]>p[4]||!adjacent(n,p[4]))return;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(adjacent(p[i],p[j])!==([1,4].includes(j-i)))return;cycles.push(p);return;}
 for(let j=n+1;j<16;j++)if(!p.includes(j)&&adjacent(p.at(-1),j))rec(p.concat(j));};rec([n]);}
 const inds=[];for(let m=0;m<65536;m++)if(vs.every(v=>!(m&bit(v))||!(nb[v]&m)))inds.push(m);
 let cases=0,weights=0,strictCases=0,methodOnly=0,maxMean=[0n,1n],maxMin=[0n,1n],maxBudget=[0n,1n],sample=null;
 const stats={};
 for(const c of cycles){
  const C=mask(c),X=c.map((_,i)=>mask(vs.filter(v=>(nb[v]&C)===(bit(c[(i+4)%5])|bit(c[(i+1)%5]))))),T=X.reduce((a,b)=>a|b,0),B=65535^T;
  check(X.every((m,i)=>(m&bit(c[i]))!==0),"literal own class");
  check(X.every((m,i)=>X.every((n,j)=>i===j||!(m&n))),"disjoint classes");
  check(vs.filter(v=>!(T&bit(v))).every(v=>{let z=nb[v]&C;return !(z&(z-1))}),"bad has at most one cycle neighbor");
  const records=[];
  for(let i=0;i<5;i++)for(let ph=0;ph<2;ph++){
   const k=(i+2)%5,j=c[(i+3+ph)%5],y=ph?i:k,F=X[i]|X[k],Z=mask(vs.filter(v=>(bit(v)&B)&&!adjacent(v,c[i])&&!adjacent(v,c[k]))),ZP=Z&nb[j];
   check(inds.includes(F)&&!(F&B)&&!((F|Z)&bit(j)),"independent base and pivot");
   check((nb[j]&F&~X[y])===0,"pivot full neighbors");
   check(vs.filter(b=>Z&bit(b)).every(b=>!(nb[b]&F&C)),"bad has no literal full neighbor");
   records.push({i,k,j,y,F,Z,ZP});
  }
  for(const b of vs.filter(v=>B&bit(v))){const n=records.filter(r=>r.Z&bit(b)).length,np=records.filter(r=>r.ZP&bit(b)).length;check(n>=6&&np<=2,"incidence");}
  cases+=10;
  // Sample exact C5-weight plus regular profile: 49/50 C5 and 1/50 regular.
  // The general algebraic bound is independent of this sample.
  const w=vs.map((_,i)=>BigInt(3038*((C&bit(i))?1:0)+5*a[i])),D=sum(w,65535),e=sum(w,B),tau=sum(w,T&~C);
  check(25n*(3n*e+2n*tau)<=2n*D,"budget");
  const maxInd=inds.reduce((t,m)=>{const x=sum(w,m);return t>x?t:x;},0n);
  check(5n*maxInd<2n*D,"strict alpha");
  const core=sum(w,255),A=sum(w,bit(8)|bit(10)|bit(12)|bit(15)),BB=sum(w,bit(9)|bit(11)|bit(13)|bit(14)),qWhole=vs.reduce((t,i)=>t+w[i]*sum(w,nb[i]),0n);
  const maxD=nb.reduce((s,m)=>sum(w,m)>s?sum(w,m):s,0n),mw=w.reduce((s,x)=>s>x?s:x,0n);
  const realRegion=2n*core<=D&&A<=BB&&25n*qWhole>4n*D*D&&40000n*maxD>13601n*D&&80n*mw<17n*D;
  if(realRegion)strictCases++;
  let qs=0n,min=null,best=null,ysum=0n,zsum=0n,zpsum=0n;
  for(const {i,k,j,y,F,Z,ZP} of records){
   const I=F|Z,fy=sum(w,F),fm=sum(w,X[y]),z=sum(w,Z),zp=sum(w,ZP),r2=D-2n*sum(w,I);
   check(0n<=r2&&r2<=2n*w[j],"feasibility");
   const w2=w.map((x,v)=>(I&bit(v))?2n*x:v===j?r2:0n);
   const q4=vs.reduce((t,v)=>t+w2[v]*sum(w2,nb[v]),0n);
   const b4=4n*r2*fm+8n*tau*z+4n*r2*zp+4n*z*z;
   check(q4<=b4,"energy upper");qs+=q4;
   if(min===null||q4<min){min=q4;best={I,j,r2:r2.toString()};}
   ysum+=4n*(D-2n*fy)*fm;zsum+=z;zpsum+=zp;
  }
  check(zsum>=6n*e&&zpsum<=2n*e,"summed incidences");
  check(25n*ysum<=40n*D*D+120n*D*e,"baseline mean");
  check(25n*qs<=40n*D*D+40n*e*(75n*e+50n*tau-2n*D),"final averaged improvement");
  check(25n*min<=4n*D*D,"sparse witness");
  if(qs*maxMean[1]>maxMean[0]*40n*D*D)maxMean=[qs,40n*D*D];if(min*maxMin[1]>maxMin[0]*4n*D*D)maxMin=[min,4n*D*D];
  if((3n*e+2n*tau)*maxBudget[1]>maxBudget[0]*D)maxBudget=[3n*e+2n*tau,D];
  stats[c.filter(v=>v<8).length]=(stats[c.filter(v=>v<8).length]??0)+1;
  if(!sample&&realRegion)sample={cycle:c,numerators:w.map(String),denominator:D.toString(),badmassNumerator:e.toString(),outsideTwinMassNumerator:tau.toString(),best,orderedEnergyNumerator:min.toString(),orderedEnergyDenominator:(4n*D*D).toString()};
  weights++;
 }
 return {graph_vertices:16,independent_sets:inds.length,cycles:cycles.length,cycles_by_number_core_vertices:stats,incidence_profiles:cases,tested_rational_weights:weights,strict_linear_remaining_region_samples:strictCases,meanQmax:maxMean.map(String),minQmax:maxMin.map(String),budgetmax:maxBudget.map(String),sample,
 scope:"Exact integer enumeration of cycle incidences and one nondegenerate rational weighting per cycle. General weighted theorem requires the algebra, energy and graph bridges; no claim of full H1."};
}
if(typeof module!=="undefined")module.exports={verifyNearC5};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verifyNearC5(),null,2));
