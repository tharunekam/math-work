"use strict";
function replay(){
 const N=BigInt, ck=(x,msg)=>{if(!x)throw Error(msg)}, sum=a=>a.reduce((x,y)=>x+y,0n), sq=x=>x*x, C=n=>n*(n-1)/2, bit=(x,i)=>(x>>i)&1;
 const pairs=m=>Array.from({length:m},(_,i)=>Array.from({length:m-i-1},(_,j)=>[i,i+j+1])).flat();
 const pop=x=>{let c=0;while(x){x&=x-1n;c++}return c};
 const counts={tables:0,slice_values:0,matchings:0,conditional_sign_values:0,actual_cube_graphs:0,actual_replacements:0,positive_surplus_vacancy:0,exact_floor_equalities:0};
 function matchings(a){
   if(!a.length)return [[]];
   const out=[];for(let j=1;j<a.length;j++)for(const p of matchings(a.filter((_,i)=>i!==0&&i!==j)))out.push([[a[0],a[j]],...p]);return out;
 }
 const mats={};for(const m of [4,6,8])mats[m]=matchings(Array.from({length:m},(_,i)=>i));
 // Implementation below uses a fixed common integer scale for all rational potentials.
 function verify(m,L,W,actual){
   const k=m/2,ps=pairs(m),D=N(m*(m-1)*(m-2)),mu=D*sum(W)/N(C(m)),row=Array(m).fill(0n);
   ps.forEach(([i,j],t)=>{row[i]+=W[t];row[j]+=W[t]});
   const a=row.map(r=>(D*r-N(m-1)*mu)/N(m-2));
   const c=L.map((l,i)=>D*l-D*sum(L)/N(m)-N(k-1)*a[i]);
   const d=ps.map(([i,j],t)=>-(D*W[t]-mu-a[i]-a[j]));
   const mat=Array.from({length:m},()=>Array(m).fill(0n));ps.forEach(([i,j],t)=>{mat[i][j]=mat[j][i]=d[t]});
   ck(sum(a)===0n&&sum(c)===0n&&mat.every(r=>sum(r)===0n),"centered decomposition");
   const A=N(k)*D*sum(L)/N(m)-N(C(k))*mu, Cs=sum(c.map(sq)),Ds=sum(d.map(sq));
   const vals=new Map();let M=null,T=0n,T2=0n,num=0n;
   for(let s=0;s<1<<m;s++){
     let P=0n;
     for(let i=0;i<m;i++)if(bit(s,i))P+=D*L[i];
     ps.forEach(([i,j],t)=>{if(bit(s,i)&&bit(s,j))P-=D*W[t]});
     if(actual){ck(P===D*actual(s),"literal replacement price");counts.actual_replacements++}
     if(M===null||P>M)M=P;
     if(pop(N(s))!==k)continue;
     let X=sum(c.filter((_,i)=>bit(s,i)));ps.forEach(([i,j],t)=>{if(bit(s,i)&&bit(s,j))X+=d[t]});
     ck(P-A===X,"slice harmonic identity");vals.set(s,X);T+=X;T2+=X*X;num++;counts.slice_values++;
   }
   ck(T===0n,"slice mean");
   const den=N(16*(m-1)*(m-3));
   ck(den*T2===num*(N(4*m*(m-3))*Cs+N(m*(m-2))*Ds),"slice variance");
   let V16sum=0n, maxV16=0n, pairMean=0n;
   for(const matching of mats[m]){
     const U=-sum(matching.map(([i,j])=>mat[i][j])); // 4 times conditional mean
     let V16=4n*sum(matching.map(([i,j])=>sq(c[i]-c[j])));
     for(let u=0;u<k;u++)for(let v=u+1;v<k;v++){
       const [i,j]=matching[u],[r,s]=matching[v];V16+=sq(mat[i][r]-mat[i][s]-mat[j][r]+mat[j][s]);
     }
     let E=0n,E2=0n,E4=0n,best=null;
     for(let h=0;h<1<<k;h++){
       let S=0;matching.forEach(([i,j],t)=>{S|=1<<(bit(h,t)?i:j)});
       const x=4n*vals.get(S)-U;E+=x;E2+=sq(x);E4+=sq(sq(x));if(best===null||x>best)best=x;counts.conditional_sign_values++;
     }
     ck(E===0n&&E2===N(1<<k)*V16,"conditional moments");
     ck(E4<=32n*N(1<<k)*V16*V16,"conditional fourth moment");
     ck(best>=0n&&128n*best*best>=V16,"one-sided conditional moment");
     ck(V16<=8n*Cs+4n*Ds,"uniform conditional variance");
     V16sum+=V16;if(V16>maxV16)maxV16=V16;pairMean+=U;counts.matchings++;
   }
   const nm=N(mats[m].length);
   ck(pairMean===0n,"matching means");
   ck(N((m-1)*(m-3))*V16sum===nm*(N(4*m*(m-3))*Cs+N((m-1)*(m-2))*Ds),"averaged conditional variance");
   ck(maxV16*nm<=4n*V16sum,"conditional variance comparison");
   ck(M>=A&&9216n*sq(M-A)>=Cs+Ds,"balanced gap");
   if(M===A)ck(Cs+Ds===0n,"zero-gap rigidity");
   counts.tables++;
 }
 let seed=129874511;const next=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 for(let code=0;code<3**6;code++){
   let x=code;const W=pairs(4).map(()=>{const y=x%3;x=Math.floor(x/3);return N(y)});
   verify(4,[0n,0n,0n,0n],W);
   verify(4,[2n,-1n,3n,-2n],W);
 }
 for(const m of [6,8])for(let t=0;t<30;t++)verify(m,Array.from({length:m},()=>N(next()%17)-8n),pairs(m).map(()=>N(next()%13)));
 for(const m of [4,6,8])verify(m,Array(m).fill(N(m-1)),pairs(m).map(()=>2n));
 function cube(m){
   const edges=[],ix=new Map(),ps=pairs(m),faces=[];
   for(let i=0;i<m;i++)for(let x=0;x<1<<m;x++)if(!bit(x,i)){const b=1n<<N(edges.length);edges.push([i,x,b]);ix.set(`${i},${x}`,b)}
   const e=(i,x)=>ix.get(`${i},${x&~(1<<i)}`);
   ps.forEach(([i,j],t)=>{for(let x=0;x<1<<m;x++)if(!bit(x,i)&&!bit(x,j))faces.push([t,e(i,x)|e(i,x^(1<<j))|e(j,x)|e(j,x^(1<<i))])});
   return {m,edges,faces,e,ps,W:1<<(m-1)};
 }
 const legal=(C,g)=>C.faces.every(([,f])=>(g&f)!==f);
 function graph(C,g){
   const m=C.m,R=Array(m).fill(0n),Q=Array(C.ps.length).fill(0n),S=N(C.faces.length),W=N(C.W),E=N(C.edges.length);
   ck(legal(C,g),"input legal");
   for(const [i,x,b] of C.edges)if(g&b)R[i]++;
   for(const [t,f] of C.faces)if(!(g&f))Q[t]++;
   const surplus=2n*sum(R)-E,V=sum(Q);
   // Price lambda = surplus*S/(2E*V) when positive; otherwise lambda=1.
   const pos=surplus>0n&&V>0n, pn=pos?surplus*S:1n,pd=pos?2n*E*V:1n;
   const L=R.map(r=>(2n*r-W)*S*pd), P=Q.map(q=>2n*E*pn*q);
   if(pos)counts.positive_surplus_vacancy++;
   let B=null;
   verify(m,L,P,s=>{
     let h=0n;
     for(const [i,x,b] of C.edges)if(bit(s,i)?!!(g&b):pop(N(x))%2===0)h|=b;
     ck(legal(C,h),"replacement legal");
     const vac=N(C.faces.filter(([,f])=>!(h&f)).length);
     const val=(2n*N(pop(h))-E)*S*pd-2n*E*pn*vac;
     if(B===null||val>B)B=val;
     return val;
   });
   if(pos){
     const deltaUnits=surplus*S*pd;
     ck(4n*N(m-1)*B>=N(m)*deltaUnits,"exact finite theta floor");
     if(4n*N(m-1)*B===N(m)*deltaUnits)counts.exact_floor_equalities++;
   }
   counts.actual_cube_graphs++;
 }
 for(const m of [4,6]){
   const C=cube(m);
   for(let t=0;t<(m===4?80:12);t++){
     const order=C.edges.map((_,i)=>i);
     for(let j=order.length-1;j>0;j--){const k=next()%(j+1);[order[j],order[k]]=[order[k],order[j]]}
     let g=0n;for(const j of order){const h=g|C.edges[j][2];if(legal(C,h))g=h}graph(C,g);
   }
 }
 const E=cube(5),D=cube(4),g=0xb6df79ef7a97e95cbff4n;
 ck(pop(g)===55&&E.faces.filter(([,f])=>!(g&f)).length===1,"Q5 known witness");
 for(let j=0;j<5;j++)for(let b=0;b<2;b++){
   const axes=Array.from({length:5},(_,i)=>i).filter(i=>i!==j);
   const lift=x=>axes.reduce((a,i,t)=>a|(bit(x,t)<<i),b<<j);
   let h=0n;for(const [i,x,z] of D.edges)if(g&E.e(axes[i],lift(x)))h|=z;graph(D,h);
 }
 return counts;
}
console.log(JSON.stringify(replay(),null,2));
