// Integer weights; energies are recorded on the unnormalised squared mass.
const check=(ok,message)=>{if(!ok)throw Error(message);};
const sum=a=>a.reduce((s,x)=>s+x,0);
const edges=(adj)=>adj.flatMap((m,i)=>adj.map((_,j)=>j).filter(j=>i<j&&(m>>j&1)).map(j=>[i,j]));
const energy=(E,w)=>E.reduce((s,[i,j])=>s+w[i]*w[j],0);
function minimum(E,w,Q){
 let best=Infinity;
 for(let bits=0;bits<2**w.length;bits++){
   const x=w.map((v,i)=>(bits>>i&1)?v:0),r=Q-sum(x);if(r<0)continue;
   if(!r){best=Math.min(best,energy(E,x));continue;}
   for(let j=0;j<w.length;j++)if(!x[j]&&r<w[j]){x[j]=r;best=Math.min(best,energy(E,x));x[j]=0;}
 }
 return best;
}
function bestCuts(E,w){
 const S=sum(w),T=energy(E,w);let best=Infinity,out=[];
 for(let s=0;s<2**(w.length-1);s++){
   const f=E.reduce((v,[i,j])=>v+(((s>>i^s>>j)&1)?0:w[i]*w[j]),0);
   if(f>best)continue;
   if(f<best){out=[];best=f;}
   const a=sum(w.filter((_,i)=>s>>i&1)),b=S-a;
   out.push({F:f,M:a*b-T+f,m:Math.min(a,b)});
 }
 return out;
}
let cuts=0,triFree=0;
for(let edgeBits=0;edgeBits<1024;edgeBits++){
 const E=[];let id=0;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(edgeBits>>id++&1)E.push([i,j]);
 const adj=Array(5).fill(0);for(const[i,j]of E){adj[i]|=1<<j;adj[j]|=1<<i;}
 if(E.some(([i,j])=>adj[i]&adj[j]))continue;triFree++;
 for(const w of [[1,1,1,1,1],[2,3,5,7,11],[1,1,2,5,9]])
  for(const {F,M,m} of bestCuts(E,w)){check(F*F*m*m<=16*M*M*M,'maximum-cut bound');cuts++;}
}
function partial(scores,w,r){
 const ids=w.map((_,i)=>i).sort((i,j)=>scores[j]-scores[i]);let selected=0;
 for(const i of ids){const x=Math.min(r,w[i]);selected+=x*scores[i];r-=x;}
 check(r===0,'partial mass');return selected;
}
let graphs=0,near=0,irregular=0;
for(const [wl,wr] of [[[1,2,3,14],[1,2,3,14]],[[1,2,4,14],[1,1,3,14]]]){
 const a=sum(wl),b=sum(wr),w=wl.concat(wr);
 // Vary every dyad of the three light sites in each part. The heavy
 // rows are complete, so these graphs test sharply localized defects.
 for(let holes=0;holes<512;holes++){
   const E=[],dl=wl.map(()=>0),dr=wr.map(()=>0);let M=0;
   for(let i=0;i<4;i++)for(let j=0;j<4;j++){
     if(i<3&&j<3&&(holes>>(3*i+j)&1)){M+=wl[i]*wr[j];dl[i]+=wr[j];dr[j]+=wl[i];}
     else E.push([i,4+j]);
   }
   graphs++;
   for(const Q of [24,26,28,30]){
     const slack=Q-Math.max(a,b),endpoint=Math.min(a*(Q-a),b*(Q-b));
     // Exact sufficient condition for the unsaturated alternative to fail.
     if((Q*Q-4*M-4*endpoint)*slack*slack<=M*M)continue;
     const formula=Math.min(a*(Q-a)-partial(dr,wr,Q-a),b*(Q-b)-partial(dl,wl,Q-b));
     check(formula===minimum(E,w,Q),'full-side formula');near++;if(M)irregular++;
   }
 }
}
const cycle=[[0,1],[1,2],[2,3],[3,4],[4,0]],examples=[];
for(const k of [12,20,40,100]){
 const h=k*k-2*k-1,w=[2*k,h,h,2*k,2],S=sum(w),Q=3*S/4;
 const best=bestCuts(cycle,w);check(best.every(c=>c.F===4*k),'pentagon internal mass');
 const deficit=S*S/8-minimum(cycle,w,Q);
 check(deficit>0&&deficit*k*k<4*S*S,'pentagon local deficit');
 examples.push({k,normalization:S,internalMassNumerator:4*k,localDeficitNumerator:deficit});
}
check(near>1000&&irregular>900,'substantial irregular cell coverage');
console.log(JSON.stringify({triFree,cuts,graphs,near,irregular,examples},null,2));
