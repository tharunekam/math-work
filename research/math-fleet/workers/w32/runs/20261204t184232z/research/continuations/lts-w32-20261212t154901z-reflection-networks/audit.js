const data = require('./network.json');
function audit(data){
const N=([x,y])=>x*x+y*y, gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a},mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sub=([x,y],[u,v])=>[x-u,y-v],rot=([x,y],e)=>e===0?[x,y]:e===1?[-x,-y]:e===2?[-y,x]:[y,-x],unit=[0,1,2,3];
let rows=[],representativeEdges=0,fullEdges=0,incidenceChecks=0,witnessChecks=0,privateChecks=0;
for(const row of data.rows){let base=row.base.map(a=>a.map(BigInt)),G=N(data.gamma.map(BigInt)),m=base.length;let output={g:row.g,r:row.r,n:row.n};for(let which of ["constructed","control"]){
let gamma=data[which==="constructed"?"gamma":"control"].map(BigInt),gamma2=mul(gamma,gamma),P=base.map(N),M=P.reduce((a,q)=>a/gcd(a,q)*q,G);
let all=new Set(), fp=new Map(), maxFiber=0,minPin=Infinity,gg=0n,root=-1n;for(let t=0n;t<G;t++)if((gamma[0]+gamma[1]*t)%G===0n){root=t;break}if(root===-1n||(root*root+1n)%G)throw Error("root");let mod=x=>((x%G)+G)%G;
function lab(i,j,e){let z=rot(mul(base[i],base[j]),e),R=mul(gamma2,z)[0],num=G*(P[i]+P[j])-2n*R,den=G*G*P[i]*P[j],d=gcd(num,den);if(num<=0n)throw Error("nonpositive");let key=(num/d)+"/"+(den/d);let val=M*M*num/den;if((M*M*num)%den)throw Error("nonintegral");return {key,val,f:String(mod(z[0]+root*z[1]))}}
for(let i=0;i<m;i++){let pin=new Map();for(let j=0;j<m;j++)for(let e of unit){const L=lab(i,j,e);representativeEdges++;fullEdges+=4;all.add(L.key);gg=gcd(gg,L.val);pin.set(L.key,(pin.get(L.key)||0)+1);if(fp.has(L.key)&&fp.get(L.key)!==L.f)throw Error("lock");fp.set(L.key,L.f)}minPin=Math.min(minPin,pin.size);maxFiber=Math.max(maxFiber,...pin.values())}
const w=row[which], minP=P.reduce((a,q)=>a<q?a:q), radDen=gg*G*minP;
if(all.size!==w.K||minPin!==w.minPin||maxFiber!==w.maxFiber||String(gg)!==w.gcd||new Set(fp.values()).size!==w.distinctFingerprints||w.radiusSquaredOverPeriodSquared[0]!=="1"||w.radiusSquaredOverPeriodSquared[1]!==String(radDen))throw Error("mismatch "+which);
let witness=0,selected=new Set(),norms=new Set();for(let L of row.lines){const u=L.u.map(BigInt);if(norms.has(String(N(u))))throw Error("duplicate line");norms.add(String(N(u)));for(let i of L.I){incidenceChecks++;if(mul(u,base[i])[0]!==P[i])throw Error("pin");for(let [j,k] of L.J){let x=lab(i,j,1),y=lab(i,k,1);if(x.key===y.key){witness++;selected.add(x.key)}else if(which==="constructed")throw Error("missing witness");witnessChecks++}}}
if(witness!==w.witness||selected.size!==w.selectedLabels)throw Error("witness count");output[which]={K:all.size,minPin,maxFiber,gcd:String(gg),witness,distinctFingerprints:new Set(fp.values()).size,normalizedRadiusSquaredDenominator:String(radDen)};
}if(output.control.K-output.constructed.K!==output.constructed.witness)throw Error("savings not accounted");rows.push(output)}
return {kind:"same-worker separate reduced-rational replay",rows,representativeEdges,fullEdges,incidenceChecks,witnessChecks}
}
console.log(JSON.stringify(audit(data),null,2));
