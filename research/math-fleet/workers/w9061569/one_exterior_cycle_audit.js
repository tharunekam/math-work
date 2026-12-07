// Independent finite regression of the exact 10/11-order theorem.
function audit(){
 const require=(x,msg)=>{if(!x)throw Error(msg)};
 const pc=x=>{let r=0;for(;x;x&=x-1)r++;return r};
 const make=(n,edges)=>{const A=Array(n).fill(0);for(const [i,j] of edges){A[i]|=1<<j;A[j]|=1<<i}return A};
 const edges=[[0,1],[2,3],[0,4],[2,4],[1,5],[3,5],[0,6],[1,7],[2,8],[3,9],[4,6],[4,8],[5,7],[5,9],[6,9],[8,7]];
 function verify(A,S){
  const N=A.length,deg=A.map(pc), L=Array(N).fill(0),p=S.length;
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   const c=pc(A[i]&A[j]);require(c<=1,"C4 free");if(!c){L[i]|=1<<j;L[j]|=1<<i}
  }
  const mask=C=>C.reduce((m,v)=>m|(1<<v),0),allS=mask(S.flat()),D=deg[S[0][0]], Hs=[];
  const Q=Array(p).fill(0),Z=[],AZ=[];
  for(let i=0;i<p;i++){
   const C=S[i],cm=mask(C);require(C.length===4&&D%2===1,"cycle degree");
   for(let j=0;j<4;j++){
    require(L[C[j]]===((1<<C[(j+1)%4])|(1<<C[(j+3)%4])),"exact leave cycle");
    require(deg[C[j]]===D&&pc(A[C[j]]&~allS)===1,"one exterior");
    require(pc(A[C[j]]&cm)===1,"internal matching");
   }
   const h0=A[C[0]]&A[C[2]],h1=A[C[1]]&A[C[3]];
   require(pc(h0)===1&&pc(h1)===1&&!(h0&h1)&&!((h0|h1)&allS),"opposite hub pair");
   Hs.push(h0|h1);
   let c=C.slice();if(!(A[c[0]]>>c[1]&1))c=[c[0],c[3],c[2],c[1]];
   const z=Array(N).fill(0);z[c[0]]=z[c[1]]=1;z[c[2]]=z[c[3]]=-1;Z.push(z);
   const apply=x=>A.map(r=>x.reduce((s,v,j)=>s+((r>>j&1)?v:0),0));
   const az=apply(z);AZ.push(az);require(apply(az).every((x,j)=>x===(D-1)*z[j]),"A^2 eigen");
   require(az.every((x,j)=>(allS>>j&1)||x===0),"zero outside");
   for(let j=0;j<i;j++){
    const b=C.map(v=>pc(A[v]&mask(S[j])));require(b.every(x=>x===b[0]&&x<=1),"quotient permutation");
    if(b[0]){Q[i]|=1<<j;Q[j]|=1<<i}
   }
  }
  require(Q.every(q=>pc(q)===D-2),"regular component quotient");
  let codegreeChecks=0;
  for(let i=0;i<p;i++)for(let j=i+1;j<p;j++){
   const c=pc(Q[i]&Q[j]),shared=pc(Hs[i]&Hs[j]),dot=AZ[i].reduce((s,x,l)=>s+x*AZ[j][l],0);
   require(dot===0&&c%2===0,"even quotient codegrees");
   require(4===2*(Q[i]>>j&1)+c+shared,"exact two-step formula");
   require(shared===0||shared===2,"identical/disjoint hubs");codegreeChecks++;
  }
  const groups=[...new Set(Hs)],k=groups.length,g=Hs.filter(x=>x===groups[0]).length;
  require(groups.every(x=>Hs.filter(y=>y===x).length===g),"equal group size");
  require(g>0&&g%2===0,"even group size");
  const hubMask=groups.reduce((s,x)=>s|x,0),h=2*k+1-D,eps=N-4*p-2*k,H=2*g+h+eps;
  require(eps===0||eps===1,"at most one nonhub");
  const T=Array(k).fill(0);
  for(let i=0;i<k;i++){
   const hubs=Array.from({length:N},(_,j)=>j).filter(j=>groups[i]>>j&1);
   require(hubs.length===2&&!(A[hubs[0]]>>hubs[1]&1),"nonadjacent hubs");
   for(const v of hubs)require(deg[v]===H,"hub degree");
   for(let j=i+1;j<k;j++){
    const b=hubs.map(v=>pc(A[v]&groups[j]));require(b.every(x=>x===b[0]&&x<=1),"hub cross block");
    if(b[0]){T[i]|=1<<j;T[j]|=1<<i}
   }
  }
  require(T.every(x=>pc(x)===h),"hub quotient degree");
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)require(pc(T[i]&T[j])<=2,"hub quotient codegree");
  require(h*(h-1)<=2*(k-1),"quotient moment");
  require(N===D*D-2*D+H+3,"two step row");
  require(N===10+eps&&D===3&&H===4+eps&&k===1&&g===2,"sharp classification");
  return {N,D,H,p,k,g,h,eps,degrees:deg,codegreeChecks};
 }
 const controls=[verify(make(10,edges),[[0,1,2,3],[6,7,8,9]]),verify(make(11,[...edges,[4,10],[5,10]]),[[0,1,2,3],[6,7,8,9]])];
 let tested=0,evenCandidates=[],oddCandidates=[],factorChecks=0;
 for(let D=3;D<=10001;D+=2){
  for(let h=0;h<=D-3;h+=2){
   const K=D-1+h,k=K/2;
   if(h*(h-1)>K-2)break;
   tested++;
   const B=D*D-3*D+4;
   if(B%(K-1))continue;
   const F=1+B/(K-1),g=(F-1)/2;
   if(!Number.isInteger(g)||g<=0||g%2)continue;
   const H=2*g+h,N=K*F,e=H-D;
   require(N===D*D-2*D+H+3,"factor row");
   require((K-F)**2+7===(H-D+1)*(H+3*D-5),"disc identity");
   require(h*h-2*h===e*(D-2+h)+D-4,"moment identity");
   require(e>=1&&e*(D-2+h)<=1,"sharp arithmetic");
   require(D===3&&H===4&&h===0,"unique even params");
   evenCandidates.push({D,H,k,g,h,N});factorChecks++;
  }
  if(2%(D-2)===0){
   const H=D+2/(D-2);
   require(D===3&&H===5,"unique odd params");
   oddCandidates.push({D,H,N:H*(D-1)+1});
  }
 }
 require(evenCandidates.length===1&&oddCandidates.length===1,"both sharp parameter cases");
 return {controls,oddDmax:10001,evenParameterChecks:tested,integralFactorChecks:factorChecks,evenCandidates,oddCandidates};
}
console.log(JSON.stringify(audit(),null,2));
