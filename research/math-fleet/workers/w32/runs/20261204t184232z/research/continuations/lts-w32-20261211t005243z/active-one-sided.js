function audit(data){
const mod=(x,p)=>(x%p+p)%p,check=(c,m)=>{if(!c)throw Error(m)};
const multiply=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const inv=(x,p)=>{let a=1n,n=p-2n;x=mod(x,p);while(n){if(n%2n)a=a*x%p;x=x*x%p;n/=2n}return a};
const factor=p=>{for(let j=1n;j*j<p;j++){let k=BigInt(Math.floor(Math.sqrt(Number(p-j*j))));if(k>=j&&k*k+j*j===p)return [k,j]}throw Error("factor")};
return data.map(row=>{
const R=row.seed.reduce((a,b)=>a*BigInt(b[0]),1n),S=row.seed.reduce((a,b)=>a*BigInt(b[1]),1n),Q=BigInt(row.Q),M=Q/5n,T=BigInt(row.T),L=BigInt(row.L);
const ps=row.seed.flat().map(BigInt).concat(T,5n),groups=2**(ps.length-1),factors=ps.slice(0,-1).map(factor).concat([[2n,1n]]);
let axes=[],pins=[];
for(let mask=0;mask<groups;mask++){
let C=[1n,0n],r=0n,roots=[];
for(let i=0;i<ps.length-1;i++){let [a,b]=factors[i];if((mask>>i)&1)b=-b;C=multiply(C,[a,b]);let p=ps[i],root=mod(-a*inv(b,p),p);roots.push(root);let w=Q/p;r+=w*inv(w,p)*(-root)}
let w=M,g=inv(M,5n),rg=mod(r+3n*w*g,Q),rh=mod(r+2n*w*g,Q);
let c=(mask>>(ps.length-2)&1)?S:R,k0=mod((rh-rg)*inv(4n*M*c,5n),5n),xg=rg+(rg%2n===0n?2n:1n)*Q,xh=xg+4n*M*c*(k0+5n*(L-1n));
let U=multiply(C,[2n,1n]),V=multiply(C,[2n,-1n]);
axes.push({uv:U,roots:roots.concat(3n),x:xh,W:4n*c*Q,mask});
axes.push({uv:V,roots:roots.concat(2n),x:xg,W:4n*c*Q,mask:mask+groups});
for(let k=0n;k<2n*L;k++){let t=c*(k0+5n*k);pins.push({z:[-2n*C[1]*t,2n*C[0]*t],c})}
}
let goodMinimum=axes.length,residuePairChecks=0,goodAxisChecks=0,axisResidueChecks=0,primeComponentChecks=0,maxResidueFiber=0,pinnedMin=Infinity,pinnedMax=0,actualEdges=0;
for(let pin of pins){
let [u,v]=pin.z,U=1n,Z=1n,O=1n,types=ps.map((p,i)=>{let t=axes[0].roots[i],a=mod(u+v*t,p),b=mod(u-v*t,p);if(a===0n&&b===0n){Z*=p;return "Z"}if(a!==0n&&b!==0n){U*=p;return "U"}O*=p;return "O"});
check(Z===pin.c&&U===5n&&O>4n*Z*U,"strong active-O criterion");
let fibers=new Map(),good=0,labels=new Set();
for(let axis of axes){
let [a,b]=axis.uv,re=axis.x-a*u-b*v,im=1n-a*v+b*u,d=mod(re*re+im*im,Q),active=1n,unitMatches=1n;
for(let i=0;i<ps.length;i++){let p=ps[i],zcomp=mod(u+v*axis.roots[i],p);if(types[i]==="O"&&zcomp!==0n)active*=p;check((d%p===0n)===(zcomp===0n),"split zero detection");primeComponentChecks++}
let isGood=active*active>4n*Z*U;if(isGood)good++;
let item={axis,active,isGood};if(!fibers.has(d))fibers.set(d,[]);fibers.get(d).push(item);axisResidueChecks++;
for(let j=0n;j<L;j++){let x=re+j*axis.W;labels.add(x*x+im*im);actualEdges++}
}
check(2*good>=axes.length,"half good axes");goodMinimum=Math.min(goodMinimum,good);goodAxisChecks+=good;
for(let fiber of fibers.values()){
maxResidueFiber=Math.max(maxResidueFiber,fiber.length);if(fiber.some(x=>x.isGood))check(fiber.length===1,"good axes singleton");
for(let i=0;i<fiber.length;i++)for(let j=i+1;j<fiber.length;j++){
let h=fiber[i],g=fiber[j],E=1n,MU=1n;
check(h.active===g.active,"active common O");
for(let k=0;k<ps.length;k++){let same=h.axis.roots[k]===g.axis.roots[k];if(!same){check(types[k]!=="O","O orientation fixed");E*=ps[k]}else if(types[k]==="U")MU*=ps[k]}
check((h.active*MU)**2n<=4n*E,"strengthened actual residue collision cost");residuePairChecks++;
}}
check(labels.size>=good*Math.ceil(Number(L)/2),"actual pinned palette lower bound");pinnedMin=Math.min(pinnedMin,labels.size);pinnedMax=Math.max(pinnedMax,labels.size);
}
return {n:row.n,axes:axes.length,pins:pins.length,goodMinimum,goodAxisChecks,axisResidueChecks,primeComponentChecks,residuePairChecks,maxResidueFiber,pinnedMin,pinnedMax,actualEdges};
})}
const fs=require('fs');const path=require('path');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'chord-coupling.json'),'utf8'))),null,2));
