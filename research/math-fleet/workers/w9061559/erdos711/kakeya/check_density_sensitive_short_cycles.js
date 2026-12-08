"use strict";
function audit(){
 const out={families:0,splitFamilies:0,cloneSites:0,paths:0,orderedPairs:0,triangleChecks:0,quadrangleChecks:0,projectionChecks:0,finiteDensityChecks:0,affineSpaceControls:0,positiveThresholds:0,failures:0};
 const ck=(v,msg)=>{if(!v)throw Error(msg)};
 function analyze(rows){
  const m=rows.length,k=rows[0].length;
  const sites=new Map(), intersections=Array.from({length:m},()=>new Map());
  for(let r=0;r<m;r++){ck(rows[r].length===k && new Set(rows[r]).size===k,"uniformity");for(let x of rows[r]){if(!sites.has(x))sites.set(x,[]);sites.get(x).push(r)}}
  let S=0,subtract=0;
  for(let [x,rs] of sites){let h=rs.length;S+=h*(h-1);subtract+=h*(h-1)**2;for(let p of rs)for(let q of rs)if(p!==q){ck(!intersections[p].has(q),"linearity");intersections[p].set(q,x)}}
  let L=0,P=0,Q8=0;for(let p=0;p<m;p++){
   let paths=new Map();
   for(let [r,x] of intersections[p])for(let [q,y] of intersections[r])if(q!==p&&x!==y){
    if(!paths.has(q))paths.set(q,[]);paths.get(q).push([x,y]);L++;
   }
   for(let arr of paths.values()){
    let fx=new Map(),fy=new Map();for(let [x,y] of arr){fx.set(x,(fx.get(x)||0)+1);fy.set(y,(fy.get(y)||0)+1)}
    let pairs=arr.length*(arr.length-1);P+=pairs;
    let deg=[...fx.values(),...fy.values()].reduce((a,v)=>a+v*(v-1),0);Q8+=pairs-deg;
    if(m<=30){let direct=0;for(let [x,y] of arr)for(let [u,v] of arr)if(x!==u&&y!==v&&x!==v&&y!==u)direct++;ck(direct===pairs-deg,"direct quadrangles");out.quadrangleChecks++;}
   }
  }
  let T=0,W=0;for(let p=0;p<m;p++)for(let [q,x] of intersections[p])if(q>p)for(let [r,y] of intersections[q])if(r>q&&y!==x&&intersections[r].has(p)){
   let z=intersections[r].get(p);if(z!==x&&z!==y){T++;W+=sites.get(x).length+sites.get(y).length+sites.get(z).length-6;}
  }
  let sumSq=rows.reduce((a,row)=>a+row.reduce((b,x)=>b+sites.get(x).length-1,0)**2,0);
  ck(L===sumSq-subtract,"direct path formula");ck(P===Q8+4*W && Q8%8===0,"cycle identity");
  ck(m*m*(P+L)>=L*L,"Cauchy");out.paths+=L;out.orderedPairs+=P;out.triangleChecks+=T;
  return {s:sites.size,m,k,S,L,P,T,Q:Q8/8,sites,intersections};
 }
 function check(rows){
  let a=analyze(rows),{m,k,s}=a,D=Math.ceil(m*k/s);
  let splitRows=rows.map(()=>[]),cloneToSite=new Map();
  for(let [x,rs] of a.sites)rs.forEach((r,i)=>{let key=x+"|"+Math.floor(i/D);splitRows[r].push(key);cloneToSite.set(key,x)});
  let v=analyze(splitRows);
  ck(v.s<=2*s && [...v.sites.values()].every(rs=>rs.length<=D),"split bound");
  ck(v.T<=a.T && v.Q<=a.Q,"cycle projection counts");
  for(let p=0;p<m;p++)for(let [q,x] of v.intersections[p]){ck(a.intersections[p].get(q)===cloneToSite.get(x),"incidence projection");out.projectionChecks++}
  if(v.s>s){out.splitFamilies++;out.cloneSites+=v.s-s}
  if(m>=s && k>=8){
   const M=BigInt(m),K=BigInt(k),N=BigInt(s),S=BigInt(v.S),L=BigInt(v.L),P=BigInt(v.P),Q=BigInt(a.Q),T=BigInt(a.T);
   ck(8n*S*N>=3n*M*M*K*K,"S lower");
   ck(32n*L*N*N>=3n*M*M*M*K**4n,"L lower");
   if(3n*M*K**4n>=64n*N*N){
    ck(P*2048n*N**4n>=9n*M**4n*K**8n,"P lower");
    ck(3072n*(Q*N+M*K*T)*N**3n>=M**4n*K**8n,"density cycle lower");
    out.positiveThresholds++;
   }out.finiteDensityChecks++;
  }out.families++;
 }
 function plane(q){
  let rows=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)rows.push(Array.from({length:q},(_,x)=>x*q+(a*x+b)%q));
  for(let x=0;x<q;x++)rows.push(Array.from({length:q},(_,y)=>x*q+y));return rows;
 }
 let seed=712,rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed};
 for(let q of [2,3,5,7,11,13]){
  let rows=plane(q);check(rows);
  if(q>=3){check(rows.filter((r,i)=>!(i<q*q&&i%q===0)));check(rows.filter((r,i)=>!(i<q*q&&i%q===1)));}
  if(q<=7)for(let z=0;z<20;z++){let sub=rows.filter(()=>rand()%5!==0);if(sub.length)check(sub)}
 }
 for(let s=5;s<=15;s++){
  let rows=[];for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)if(i===0||rand()%3!==0)rows.push([i,j]);check(rows)
 }
 for(let z=0;z<100;z++){
  let rows=[],pairs=new Set();for(let j=0;j<60;j++){let row=[...new Set(Array.from({length:3},()=>rand()%13))];if(row.length!==3)continue;row.sort((a,b)=>a-b);let keys=[row[0]+","+row[1],row[0]+","+row[2],row[1]+","+row[2]];if(keys.every(x=>!pairs.has(x))){keys.forEach(x=>pairs.add(x));rows.push(row)}}if(rows.length)check(rows)
 }
 function choose(n,r){if(n<BigInt(r))return 0n;let x=1n;for(let j=1n;j<=BigInt(r);j++)x=x*(n-j+1n)/j;return x}
 for(let q0 of [2,3,5,7,11,13,17,31,101,257])for(let dim=2;dim<=5;dim++){
  let k=BigInt(q0),s=k**BigInt(dim),h=(s-1n)/(k-1n),m=s*h/k;
  let orderedIntersect=s*h*(h-1n),orderedDisjoint=m*(m-1n)-orderedIntersect;
  let L=orderedIntersect*(k-1n)**2n+orderedDisjoint*k*k;
  let P=orderedIntersect*(k-1n)**2n*((k-1n)**2n-1n)+orderedDisjoint*k*k*(k*k-1n);
  let T=choose(s,3)-m*choose(k,3);
  let Q=3n*(choose(s,4)-m*choose(k,3)*(s-k)-m*choose(k,4));
  ck(P===8n*Q+12n*(h-2n)*T,"affine cycle identity");ck(L===m*k*(k-1n)*(h-1n)**2n,"affine path identity");
  if(k>=8n&&3n*k*k*h*h>=64n*m){ck(3072n*(Q+h*T)>=k**4n*h**4n,"affine positive threshold");out.positiveThresholds++}
  out.affineSpaceControls++;
 }
 return out;
}
console.log(JSON.stringify(audit(),null,2));
