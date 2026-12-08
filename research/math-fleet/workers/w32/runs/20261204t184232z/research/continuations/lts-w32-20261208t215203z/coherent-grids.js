// Research only: exact complete cross palettes for coherent quotient grids.
function experiment(){
const P=[[5,13,17,29,37],[1009,1013,1021,1033,1049]],ps=P.flat(),q=ps.reduce((a,p)=>a*BigInt(p),1n),abs=x=>x<0n?-x:x;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([x,y])=>x*x+y*y,sub=([x,y],[u,v])=>[x-u,y-v],D=(a,b)=>norm(sub(a,b)),key=([x,y])=>x+','+y;
function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
function split(p){for(let i=1;i*i<p;i++)for(let j=i;j*j+i*i<=p;j++)if(i*i+j*j===p)return [BigInt(i),BigInt(j)];throw Error('not split')}
const factors=ps.map(split),primes=ps.map(BigInt);
function cmp(a,b){return a<b?-1:a>b?1:0}
function Z(a,q){return gcd(q,gcd(...a))}
function diameter(C){let m=0n;for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const d=D(C[i],C[j]);if(d>m)m=d}return m}
function quotients(){
 const L=[];for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++)if(x||y)L.push([BigInt(x),BigInt(y)]);
 return L.sort((a,b)=>cmp(norm(a),norm(b))||cmp(a[0],b[0])||cmp(a[1],b[1]));
}
const Q=quotients();
function make(mode,quota){
 const A=[],B=[];
 for(let i=0;i<5;i++)for(let j=0;j<5;j++){
  const z=BigInt(P[0][i]*P[1][j]);let alpha=[z,0n];
  const flip=new Set();
  if(mode==='minimal'){if(j===0)flip.add(P[0][(i+1)%5]);if(i===0)flip.add(P[1][(j+1)%5]);}
  if(mode==='cyclic'){flip.add(P[0][(i+1)%5]);flip.add(P[1][(j+1)%5]);}
  for(let l=0;l<ps.length;l++){
   const p=ps[l];if(p===P[0][i]||p===P[1][j])continue;
   const [x,y]=factors[l];alpha=mul(alpha,[x,flip.has(p)?-y:y]);
  }
  if(norm(alpha)!==q*z)throw Error('ideal norm');
  const colors=[[],[]];for(const u of Q){
   const a=mul(alpha,u),c=Number(norm(a)%2n);
   if(Z(a,q)!==z||colors[c].length>=quota)continue;
   colors[c].push(a);
   if(colors.every(x=>x.length===quota))break;
  }
  if(colors.some(x=>x.length!==quota))throw Error('quota');A.push(...colors[0]);B.push(...colors[1]);
 }
 return [A,B];
}
function analyze(A,B,q,blocks){
 const n=A.length;if(n!==B.length||new Set([...A,...B].map(key)).size!==2*n)throw Error('disjoint');if([...A,...B].some(a=>norm(a)%q))throw Error('isotropic');
 const diam=[diameter(A),diameter(B)],pal=new Map();let g=0n,blockChecks=0,pairChecks=0;
 for(const a of A)for(const b of B){const k=D(a,b);g=gcd(g,k);pal.set(k,(pal.get(k)||0)+1);pairChecks++;for(const block of blocks){if(!block.some(p=>k%BigInt(p)===0n))throw Error('coverage');blockChecks++}}
 let fibers=0,ordered=0,confinementChecks=0,repeatFibers=0,maxFiber=0,minPin=n,uniqueFar=0,cubeChecks=0,weightedChecks=0,nontrivE=0,nontrivRepeatedE=0,sharpNum=0n,sharpDen=1n;
 for(let side=0;side<2;side++){
  const C=side?B:A,Opp=side?A:B,D2=diam[1-side];
  for(const a of C){
   const z=Z(a,q),row=new Map();let weighted=0;
   for(const b of Opp){const k=D(a,b);if(!row.has(k))row.set(k,[]);row.get(k).push(b)}
   minPin=Math.min(minPin,row.size);
   for(const [k,bs] of row){
    const e=q/gcd(q,k),r=BigInt(bs.length),L=q*e/z;
    if(q%(e*z))throw Error('Z partition');fibers++;if(e>1n)nontrivE++;
    maxFiber=Math.max(maxFiber,bs.length);
    const far=e*q>D2*z;
    if(far){if(r!==1n)throw Error('far unique');uniqueFar++}
    if(r>1n){
     repeatFibers++;if(e>1n)nontrivRepeatedE++;ordered+=Number(r*(r-1n));
     if(r**3n*e*q>1024n*D2*z)throw Error('cube');cubeChecks++;
     const num=r**3n*e*q,den=D2*z;if(num*sharpDen>sharpNum*den){sharpNum=num;sharpDen=den}
     for(let i=0;i<bs.length;i++)for(let j=0;j<i;j++){
      const delta=sub(bs[i],bs[j]);if(delta.some(x=>x%e)||norm(delta)%L||norm(delta)<L)throw Error('confinement');confinementChecks++;
     }
    }
    const upper=far?1:Math.max(1,Math.cbrt(Number(1024n*D2*z)/Number(e*q)));
    if(bs.length>upper+1e-9)throw Error('upper');
    weighted+=bs.length/upper;
   }
   if(weighted>row.size+1e-8)throw Error('weighted');weightedChecks++;
  }
 }
 return {n,K:pal.size,gcd:String(g),pairChecks,blockChecks,diam:diam.map(String),fibers,ordered,confinementChecks,repeatFibers,maxFiber,minPin,uniqueFar,cubeChecks,weightedChecks,nontrivE,nontrivRepeatedE,maxCubeRatio:[String(sharpNum),String(sharpDen)]};
}
const results=[];
for(const quota of [4,8,16])for(const mode of ['aligned','minimal','cyclic']){
 const [A,B]=make(mode,quota);results.push({mode,quota,...analyze(A,B,q,P)});
}
// Dense genuine norm-congruence masks, separate stress scope (no block coverage required).
const stress=[];
for(const m of [5,65,1105]){
 const qq=BigInt(m),C=[];for(let x=-90;x<=90;x++)for(let y=-90;y<=90;y++){
  const a=[BigInt(x),BigInt(y)];if(norm(a)<=8100n&&norm(a)%qq===0n)C.push(a);
 }
 C.sort((a,b)=>cmp(norm(a),norm(b))||cmp(a[0],b[0])||cmp(a[1],b[1]));
 const a=C.filter(x=>norm(x)%2n===0n),b=C.filter(x=>norm(x)%2n===1n),n=Math.min(a.length,b.length,220);
 stress.push({q:m,...analyze(a.slice(0,n),b.slice(0,n),qq,[])});
}
return {blocks:P,q:String(q),results,stress};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(experiment(),null,2));
