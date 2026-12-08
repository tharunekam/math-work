"use strict";
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a}
function tau(a){a=Math.abs(a);let t=0;for(let i=1;i*i<=a;i++)if(a%i===0)t+=i*i===a?1:2;return t}
function prime(a){if(a<2)return false;for(let i=2;i*i<=a;i++)if(a%i===0)return false;return true}
function det(a,b,c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])}
function main(){
 let seed=0x711dec08;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 const out={factorCases:0,factorPairs:0,validFactorPairs:0,families:0,cyclicFamilies:0,largeOffsetFamilies:0,primeFamilies:0,cliques:0,goodCliques:0,rankThreeControls:0,nonMenelausControls:0,cycleChecks:0,minorChecks:0,menelausChecks:0,baseExtensionGroups:0,divisorChecks:0,primeUniqueChecks:0,failures:0};
 for(let z=0;z<2000;z++){
   const k=3+rand(24);
   function pair(){let a=rand(k),b=rand(k-1);if(b>=a)b++;return [a,b]}
   const [a1,b1]=pair(),[a,b]=pair(),[c,d]=pair();let x;do{x=rand(k)}while(x===a1||x===b1);
   const u=x-a1,v=x-b1,A=b-a,C=d-c,N=u*v*A*C;let good=0;
   for(let y=0;y<k;y++)for(let z=0;z<k;z++){
     const Y=y-a,Z=z-c;
     const f=u*Y*Z===v*(Y-A)*(Z-C);
     const g=((u-v)*Y+v*A)*((u-v)*Z+v*C)===N;
     if(f!==g)throw Error("factor equivalence");out.factorPairs++;if(f){good++;out.validFactorPairs++}
   }
   if(good>2*tau(N))throw Error("factor divisor count");out.factorCases++;
 }
 function family(ds,starts,k,cyclic,primeControl,large){
   const n=Math.max(...ds),M=BigInt(6*(k-1)*n+13),mod=x=>((x%M)+M)%M;
   const rows=ds.map((d,i)=>Array.from({length:k},(_,j)=>{let x=starts[i]+BigInt(d*j);return cyclic?mod(x):x}));
   if(rows.some(row=>new Set(row).size!==k))throw Error("row not distinct");
   out.families++;if(cyclic)out.cyclicFamilies++;if(large)out.largeOffsetFamilies++;if(primeControl)out.primeFamilies++;
   const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], groups=new Map();
   for(let a=0;a<ds.length;a++)for(let b=a+1;b<ds.length;b++)for(let c=b+1;c<ds.length;c++)for(let d=c+1;d<ds.length;d++){
     const ids=[a,b,c,d],steps=ids.map(i=>ds[i]);
     const hit=pairs.map(([i,j])=>{const list=[];for(let u=0;u<k;u++)for(let v=0;v<k;v++)if(rows[ids[i]][u]===rows[ids[j]][v])list.push({s:rows[ids[i]][u],u,v});return list});
     if(hit.some(h=>!h.length))continue;
     let chosen=[],seen=new Set();
     function walk(t){
       if(t<6){for(const h of hit[t])if(!seen.has(h.s)){seen.add(h.s);chosen.push(h);walk(t+1);chosen.pop();seen.delete(h.s)}return}
       out.cliques++;
       const I=Array.from({length:4},()=>Array(4).fill(-1));
       pairs.forEach(([i,j],p)=>{I[i][j]=chosen[p].u;I[j][i]=chosen[p].v});
       function rel(i,j,l){let r=[0,0,0,0];r[i]=I[i][j]-I[i][l];r[j]=I[j][l]-I[j][i];r[l]=I[l][i]-I[l][j];return r}
       const R=[rel(0,1,2),rel(0,1,3),rel(0,2,3)];
       for(const r of R){if(r.reduce((s,v,i)=>s+v*steps[i],0)!==0)throw Error("cycle equation");out.cycleChecks++}
       const minors=steps.map((_,i)=>{let q=R.map(r=>r.filter((_,j)=>j!==i));return (i%2?-1:1)*det(...q)});
       if(minors.some(x=>Math.abs(x)>6*(k-1)**3))throw Error("minor bound");out.minorChecks+=4;
       const rank3=minors.some(x=>x!==0),G=steps.reduce(gcd),good=Math.max(...steps)/G>6*(k-1)**3;
       if(rank3){
         out.rankThreeControls++;
         const g=minors.reduce(gcd);
         if(minors.some((v,i)=>Math.abs(v/g)!==steps[i]/G)||good)throw Error("primitive kernel");
       }
       function menelaus(base,other){
         const [i,j,l]=base;
         let u=I[i][other]-I[i][j],v=I[i][other]-I[i][l];
         let Y=I[l][other]-I[l][i],A=I[l][j]-I[l][i];
         let Z=I[j][other]-I[j][l],C=I[j][i]-I[j][l];
         return {u,v,Y,A,Z,C,valid:u*Y*Z===v*(Y-A)*(Z-C)};
       }
       let test=menelaus([0,1,2],3);
       if(!test.valid)out.nonMenelausControls++;
       if(good){
         out.goodCliques++;if(rank3||!test.valid)throw Error("rank barrier");
         for(let o=0;o<4;o++){
           const b=[0,1,2,3].filter(i=>i!==o),[i,j,l]=b;
           const q=menelaus(b,o),{u,v,Y,A,Z,C}=q;
           if(!q.valid||((u-v)*Y+v*A)*((u-v)*Z+v*C)!==u*v*A*C)throw Error("Menelaus");
           out.menelausChecks++;
           // Lift from the first base intersection, using integer row indices.
           const xi=(I[i][o]-I[i][j])*steps[i],xj=(I[j][o]-I[j][i])*steps[j];
           const gap=xj-xi;
           if(!gap||gap%steps[o]||Math.abs(gap)>n*(k-1))throw Error("extension divisor");
           if(gap!==(I[o][j]-I[o][i])*steps[o])throw Error("fixed lift");
           out.divisorChecks++;
           const key=JSON.stringify([ids[i],ids[j],ids[l],I[i][j],I[i][l],I[j][i],I[j][l],I[l][i],I[l][j],I[i][o]]);
           if(!groups.has(key))groups.set(key,{N:u*v*A*C,pairs:new Map()});
           const g=groups.get(key),p=Y+","+Z;
           if(g.N!==u*v*A*C)throw Error("base fixed");
           if(!g.pairs.has(p))g.pairs.set(p,{gap,ds:new Set()});
           const z=g.pairs.get(p);if(z.gap!==gap||z.ds.has(steps[o]))throw Error("extension assignment duplicate");z.ds.add(steps[o]);
           if(primeControl){if(z.ds.size>1)throw Error("prime uniqueness");out.primeUniqueChecks++}
         }
       }
     }
     walk(0);
   }
   for(const g of groups.values()){
     if(g.pairs.size>2*tau(g.N))throw Error("actual extension factor bound");
     for(const p of g.pairs.values())if(p.ds.size>tau(p.gap))throw Error("actual extension divisor bound");
     out.baseExtensionGroups++;
   }
 }
 function planar(a,M,k,cyclic,primeControl,offset){
   const starts=a.map((v,i)=>{let t=v+Math.min(...a.filter((_,j)=>j!==i))-1;return offset+BigInt(M*t+v*t-v*v)});
   family(a.map(v=>M+v),starts,k,cyclic,primeControl,offset>1000000000000n||offset< -1000000000000n);
 }
 const offsets=[0n, -987654321012345678901234567890n, 123456789012345678901234567890n];
 for(const a of [[0,1,2,3],[0,1,3,5,7],[0,2,4,6,8,10],[0,1,2,4,5,7,8]]){
   const k=Math.max(...a)+2;
   for(const offset of offsets)for(const cyclic of [false,true])planar(a,1000003,k,cyclic,false,offset);
 }
 let pc=0;for(let M=5000;M<1000000&&pc<8;M++)if([0,2,6,8].every(a=>prime(M+a))){
   for(const cyclic of [false,true])planar([0,2,6,8],M,10,cyclic,true,offsets[pc%3]);pc++;
 }
 if(pc!==8)throw Error("missing prime controls");
 for(let j=0;j<180;j++){
   let ds=[2,3,5,7];if(j%2)ds=[3,4,5,6,7];
   let starts=ds.map(()=>BigInt(rand(17)-8));
   family(ds,starts,7+rand(4),!!(j%3===0),false,false);
 }
 if(!out.goodCliques||!out.rankThreeControls||!out.nonMenelausControls||!out.primeUniqueChecks)throw Error("missing controls");
 return out;
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={main};
