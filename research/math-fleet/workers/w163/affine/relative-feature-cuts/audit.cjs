'use strict';
function audit(){
 let seed=0x7c163043;
 const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const R=n=>rand()%n;
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const rank=xs=>{let a=[];for(let x of xs){while(x){let k=31-Math.clz32(x);if(a[k])x^=a[k];else{a[k]=x;break}}}return a.filter(Boolean).length};
 const chk=(p,msg)=>{if(!p)throw Error(msg)};
 let counts={cases:0,planeExpansion:0,polarExpansion:0,collisionChecks:0,rankDistanceChecks:0,operatorChecks:0,relativeCutChecks:0,jointKernelChecks:0,momentChecks:0,nonzeroExceptions:0};
 for(let m=3;m<=5;m++)for(let rep=0;rep<36;rep++){
   const n=1<<m,h=rep%2?2:4,e=1<<h, edges=[];
   for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)edges.push([i,j]);
   const lab=edges.map(()=>R(e)),lin=R(1<<edges.length),constant=R(2);
   const wedge=(x,y)=>{let z=0;edges.forEach(([i,j],k)=>{z|=((((x>>i)&1)*((y>>j)&1))^(((x>>j)&1)*((y>>i)&1)))<<k});return z};
   const F=z=>{let x=0;for(let i=0;i<lab.length;i++)if(z>>i&1)x^=lab[i];return x};
   const pair=(a,b)=>{let c=0;for(let i=0;i<h;i+=2)c^=((a>>i&1)*(b>>(i+1)&1))^((a>>(i+1)&1)*(b>>i&1));return c};
   const Q=z=>{let a=F(z),q=constant^parity(z&lin);for(let i=0;i<h;i+=2)q^=(a>>i&1)*(a>>(i+1)&1);return q};
   const M=(l,x,y)=>pair(F(wedge(x,y)),l);
   const V=Array.from({length:n},(_,i)=>i),basis=Array.from({length:m},(_,i)=>1<<i);
   const ranks=Array.from({length:e},(_,l)=>rank(basis.map(x=>basis.reduce((a,y,j)=>a|(M(l,x,y)<<j),0))));
   const minrank=Math.min(...ranks.slice(1));
   for(let l=0;l<e;l++)for(let k=0;k<l;k++){
     let z=rank(basis.map(x=>basis.reduce((a,y,j)=>a|((M(l,x,y)^M(k,x,y))<<j),0)));
     chk(z===ranks[l^k]&&z>=minrank,"rank distance");counts.rankDistanceChecks++;
   }
   let U=V.filter(()=>R(4)!==0);if(!U.length)U=[0];
   let anchors=Array.from({length:rep%2?2:4},()=>R(n)),s=anchors.reduce((a,b)=>a^b,0);
   if(!s){anchors[0]^=1;s=1}
   const H=w=>anchors.reduce((p,a)=>p^Q(wedge(a,w)),0);
   const L=(x,y)=>H(x^y)^H(x)^H(y)^H(0);
   for(const x of V)for(const y of V){
     const actual=anchors.reduce((p,a)=>p^Q(wedge(a^x,a^y)),0);
     const pred=pair(F(wedge(x,y)),F(wedge(s,x^y)))^H(x^y);
     chk(actual===pred,"even mask");counts.planeExpansion++;
     chk(L(x,y)===basis.reduce((p,a)=>p^(x&a?basis.reduce((q,b)=>q^(y&b?L(a,b):0),0):0),0),"polar bilinear");counts.polarExpansion++;
   }
   const pc=V.map(x=>F(wedge(s,x))),hist=Array(e).fill(0);
   for(const x of U)hist[pc[x]]++;
   const C=hist.reduce((a,b)=>a+b*b,0);
   for(let l=0;l<e;l++){
     let c=0;for(let a=0;a<e;a++)c+=hist[a]*hist[a^l];
     let brute=0;for(const x of U)for(const y of U)if(pc[x^y]===l)brute++;
     chk(c===brute&&c<=C,"collision");counts.collisionChecks++;
   }
   // Exact Gram kernel identity for bilinear characters, including arbitrary H-polar correction.
   const rankL=l=>rank(basis.map(x=>basis.reduce((p,y,j)=>p|((M(l,x,y)^L(x,y))<<j),0)));
   const rho=Array.from({length:e},(_,l)=>rankL(l));
   const exceptional=rho.map((r,l)=>[r,l]).filter(([r])=>2*r<minrank);
   chk(exceptional.length<=1,"unique exceptional");
   if(minrank>0){let l=1+R(e-1), rr=ranks.map((_,k)=>ranks[k^l]), ex=rr.map((r,k)=>[r,k]).filter(([r])=>2*r<minrank);chk(ex.length===1&&ex[0][1]===l,"nonzero exception");counts.nonzeroExceptions++}
   for(let l=0;l<e;l++)for(const x of V){
     let sum=0;for(const y of V)sum+=(-1)**(M(l,x,y)^L(x,y));
     let zero=basis.every(y=>(M(l,x,y)^L(x,y))===0);
     chk(sum===(zero?n:0),"Walsh");counts.operatorChecks++;
   }
   for(let j=0;j<16;j++){
     const f=V.map(()=>R(2)?1:-1),g=V.map(()=>R(2)?1:-1);
     let total=0,high=0,exception=0;
     const fa=Array(e).fill(0),gb=Array(e).fill(0);
     for(const x of U){fa[pc[x]]++;gb[pc[x]]++}
     for(const x of U)for(const y of U){
       let l=pc[x]^pc[y],term=f[x]*g[y]*(-1)**(M(l,x,y)^L(x,y));
       total+=term;if(exceptional.some(t=>t[1]===l))exception+=term;else high+=term;
     }
     let bound=0;for(let a=0;a<e;a++)for(let b=0;b<e;b++)if(!exceptional.some(t=>t[1]===(a^b)))bound+=n*Math.pow(2,-rho[a^b]/2)*Math.sqrt(fa[a]*gb[b]);
     chk(Math.abs(exception)<=C&&Math.abs(high)<=bound+1e-7&&Math.abs(total)<=C+bound+1e-7,"relative cut");counts.relativeCutChecks++;
   }
   // Joint-map kernel size and Jensen moment for arbitrary finite reservoirs.
   const S=V.slice(1).filter(()=>R(2)===1);if(S.length<2)S.push(1,2);const SS=[...new Set(S)];
   const zhist=Array(n).fill(0);for(const x of U)for(const y of U)zhist[x^y]++;
   let sumC=0, moment=0, dep=0,minJoint=2*m;
   for(const z of V){let k=SS.filter(a=>F(wedge(a,z))===0).length;sumC+=zhist[z]*k;moment+=zhist[z]*k*k}
   for(const a of SS)for(const b of SS){
     if(a===b){dep++;continue}
     const mat=basis.map(x=>F(wedge(a,x))|(F(wedge(b,x))<<h)),r=rank(mat);
     let kernel=V.filter(z=>F(wedge(a,z))===0&&F(wedge(b,z))===0).length;
     chk(kernel===(1<<(m-r)),"joint rank");counts.jointKernelChecks++;minJoint=Math.min(minJoint,r);
   }
   let Lsize=U.length,ss=SS.length;
   chk(sumC*sumC<=Lsize*Lsize*moment,"Jensen");
   let bound=dep/(ss*ss)+Math.min(1,Math.pow(2,m-minJoint)/Lsize);
   chk(moment/(ss*ss*Lsize*Lsize)<=bound+1e-9,"moment bound");counts.momentChecks++;counts.cases++;
 }
 return counts;
}
console.log(JSON.stringify(audit()));
