function replayFar(expected){
 const pf=[[1,2],[3,2],[1,4],[5,2],[1,6],[5,4],[7,2],[5,6],[3,8],[5,8],[9,4],[1,10]].map(x=>x.map(BigInt)),norm=([a,b])=>a*a+b*b,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],dot=([a,b],[c,d])=>a*c+b*d,det=([a,b],[c,d])=>a*d-b*c;
 const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
 let total={cases:0,edges:0,fields:0,predicates:0,farPairs:0,witnesses:0,strong:0,closedFormChecks:0};
 for(const e of expected){
  const {h,H}=e,p=pf.slice(0,h),F=(1<<h)-1,P=t=>p.reduce((r,z,j)=>t&(1<<j)?r*norm(z):r,1n),Q=P(F);
  const fac=(t,j)=>[p[j][0],t&(1<<j)?-p[j][1]:p[j][1]],alpha=t=>p.reduce((z,_,j)=>mul(z,fac(t,j)),[1n,0n]);
  const choices=[];
  for(let s=1;s<F;s++)if(s<(F^s)){const c=P(s)>P(F^s)?P(s):P(F^s);choices.push([s,c])}
  choices.sort((a,b)=>a[1]===b[1]?a[0]-b[0]:a[1]<b[1]?-1:1);
  for(const ctl of [false,true]){
   const A=[],witness=[];
   const ins=(t,b)=>{const i=A.length;for(const sign of [1n,-1n]){const a=b.map(v=>v*sign);A.push({t,b:a,z:mul(alpha(t),a)})}return i};
   ins(0,[1n,0n]);ins(F,[1n,0n]);
   for(const [s0] of choices.slice(0,H/2))for(const s of [s0,F^s0]){
    const t=P(s)**2n>=Q?0:F,D=t^s;
    let gamma=[1n,0n];for(let j=0;j<h;j++)if(D&(1<<j))gamma=mul(gamma,fac(t,j));
    const [u,v]=gamma;
    const b1=[1n-u-v,u-v],b2=[1n+u-v,u+v];
    const i=ins(s,[ctl?-b1[1]:b1[1],-b1[0]]),j=ins(s,[ctl?-b2[1]:b2[1],-b2[0]]);
    witness.push([t?2:0,i,j,P(D),v]);
   }
   const n=A.length,R2=A.reduce((r,a)=>norm(a.b)>r?norm(a.b):r,0n),mat=[],palette=new Set();
   let edges=0,g=0n,predicates=0,farPairs=0,farTriples=0,uniqueStrong=0,supportPairs=0,strict=0;
   for(const a of A){
    let active=F;
    for(let j=0;j<h;j++)if(det(fac(a.t^(1<<j),j),a.b)%norm(p[j])===0n)active^=1<<j;
    const pa=P(active),bound=4n*R2*Q/pa,groups=new Map(),row=[];
    for(let j=0;j<n;j++){
     const b=A[j],d=norm(a.z)+norm(b.z)+2n*det(a.z,b.z),D=(a.t^b.t)&active;
     let S=0;
     for(let l=0;l<h;l++)if(active&(1<<l)){
      const odd=(d%norm(p[l])!==0n);
      if(odd)S|=1<<l;
      if(odd!==Boolean((D&(1<<l))&&dot(fac(a.t,l),b.b)%norm(p[l])!==0n))throw Error("linear support");
      predicates++;
     }
     if(norm(b.b)%P(D&~S)!==0n)throw Error("budget");
     if(!groups.has(d))groups.set(d,[]);groups.get(d).push({j,D,S});
     row.push(d);palette.add(d);g=gcd(g,d);edges++;
    }
    mat.push(row);
    for(const f of groups.values()){
     let count=0;
     for(const u of f){
      if(P(u.D)**2n>=pa)count++;
      if(P(u.D)>norm(A[u.j].b)*bound){uniqueStrong++;if(f.length!==1)throw Error("strong");}
      for(const v of f)if(u.j<v.j){const x=A[u.j].z,y=A[v.j].z,nd=norm(x)+norm(y)-2n*dot(x,y);if(nd%(pa*P(u.S))!==0n||P(u.S)>bound)throw Error("pair");supportPairs++}
     }
     farPairs+=count*(count-1)/2;farTriples+=count*(count-1)*(count-2)/6;
    }
    if(pa>(bound*R2)**2n)strict++;
   }
   let actualWitness=0;
   for(const [i,j,k,pd,v] of witness){
    if(mat[i][j]===mat[i][k])actualWitness++;
    if(!ctl){const d=(Q/pd)*(pd*pd+(2n*v-pd)**2n);if(d!==mat[i][j]||d!==mat[i][k])throw Error("closed form");total.closedFormChecks+=2;}
   }
   const got={n,K:palette.size,R2:String(R2),Q:String(Q),g:String(g),subperiod:R2<Q,edges,predicates,farPairs,farTriples,uniqueStrong,supportPairs,strict,actualWitness};
   const want=ctl?e.control:e.constructed;
   for(const [k,v] of Object.entries(got)){if(JSON.stringify(v)!==JSON.stringify(want[k]))throw Error("mismatch "+[h,H,ctl,k,v,want[k]]);total.fields++}
   total.cases++;total.edges+=edges;total.predicates+=predicates;total.farPairs+=farPairs;total.witnesses+=actualWitness;total.strong+=uniqueStrong;
  }
 }
 return total;
}
console.log(JSON.stringify(replayFar(require('./far-pairs.json')),null,2));
