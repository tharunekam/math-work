function verify(){
 const shapes=[[2],[3],[2,2],[2,3],[3,3],[2,2,2],[2,3,3],[2,2,2,2],[2,2,2,2,2],[3,3,3],[4,5],[2,7,2]];
 let seed=0x41c0ffee;
 function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
 const log2=Math.log(2), tol=2e-9;
 const check=(b,msg)=>{if(!b)throw new Error(msg)};
 const near=(a,b,msg)=>check(Math.abs(a-b)<tol*Math.max(1,Math.abs(a),Math.abs(b)),`${msg}: ${a} != ${b}`);
 const kap=r=>Math.max(1,r*(r*Math.log(r)-r+1)/((r-1)**2));
 const entropy=p=>-p.reduce((a,v)=>v>0?a+v*Math.log(v):a,0);
 const stats={laws:0,integerTriples:0,maskMembershipChecks:0,conditionalCollisionChecks:0,entropyIdentities:0,finalBounds:0,coordinateKLChecks:0};
 for(const rs of shapes){
  const k=rs.length,R=rs.reduce((a,b)=>a*b,1),L=1<<k,full=L-1;
  const points=Array.from({length:R},(_,v)=>rs.map(r=>{let x=v%r;v=Math.floor(v/r);return x}));
  const projection=Array.from({length:L},(_,s)=>points.map(x=>{let v=0,t=1;for(let i=0;i<k;i++)if(s>>i&1){v+=t*x[i];t*=rs[i]}return v}));
  for(let mode=0;mode<10;mode++){
   const w=points.map((x,j)=>mode===0?1:mode===1?(j===0?50:1):mode===2?(x.every(y=>y===0)?3:x.every(y=>y===1)?5:0):mode===3?(x.reduce((a,b)=>a+b,0)%2===0?1:0):rand()%32);
   const W=w.reduce((a,b)=>a+b,0);if(!W)continue;
   const p=w.map(v=>v/W),H=entropy(p),Delta=Math.log(R)-H;
   const marg=projection.map(v=>{const a=Array(R).fill(0);v.forEach((j,i)=>a[j]+=w[i]);return a});
   const ent=marg.map(a=>entropy(a.map(v=>v/W)));
   const f=ent.reduce((a,b)=>a+b,0)/L,d=Math.log(R)-2*f;
   let sumDef=0,sumColl=0;
   for(let i=0;i<k;i++){
    let di=0,ci=0;
    for(let t=0;t<L;t++)if(!(t>>i&1)){
     let hs=ent[t|1<<i]-ent[t],cc=0;
     const groups=new Map();
     for(let j=0;j<R;j++){const g=projection[t][j];if(!groups.has(g))groups.set(g,Array(rs[i]).fill(0));groups.get(g)[points[j][i]]+=w[j]}
     for(const a of groups.values()){
      const m=a.reduce((x,y)=>x+y,0);if(!m)continue;
      const q=a.map(v=>v/m),col=q.reduce((x,y)=>x+y*y,0),def=Math.log(rs[i])-entropy(q);
      check(kap(rs[i])*(col-1/rs[i])<=def+tol,"conditional KL lower bound");
      stats.coordinateKLChecks++;cc+=m/W*col;
     }
     di+=(Math.log(rs[i])-hs)/(L/2);ci+=cc/(L/2);
    }
    check(ci<=1/rs[i]+di/kap(rs[i])+tol,"mean collision");
    sumDef+=di;sumColl+=ci;stats.conditionalCollisionChecks++;
   }
   check(sumDef<=2*Delta-d+tol,"conditional deficit sum");
   let exactNum=0,maskMass=0,kl=0,expectedAll=0,postEnt=0;
   for(let x=0;x<R;x++)for(let y=0;y<R;y++)for(let z=0;z<R;z++){
    let forcedX=0,forcedY=0,a=0,bad=false;
    for(let i=0;i<k;i++){let xx=points[x][i]===points[z][i],yy=points[y][i]===points[z][i];if(!xx&&!yy){bad=true;break}if(xx&&yy)a++;else if(xx)forcedX|=1<<i;else forcedY|=1<<i}
    let count=0,weight=0,weightLog=0;
    for(let s=0;s<L;s++){
     const actual=projection[s][x]===projection[s][z]&&projection[full^s][y]===projection[full^s][z];
     const rule=!bad&&(s&forcedX)===forcedX&&(s&forcedY)===0;
     check(actual===rule,"mask membership");stats.maskMembershipChecks++;
     if(actual){count++;if(w[x]&&w[y]&&w[z]){let v=W*W/(L*marg[s][projection[s][z]]*marg[full^s][projection[full^s][z]]);weight+=v;weightLog+=v*Math.log(v)}}
    }
    check(count===(bad?0:2**a),"posterior mask support");
    stats.integerTriples++;
    if(bad)continue;
    exactNum+=w[x]*w[y]*w[z];
    if(weight>0){let prod=p[x]*p[y]*p[z],q=prod*weight;maskMass+=q;kl+=q*Math.log(weight);expectedAll+=q*a;postEnt+=prod*(weight*Math.log(weight)-weightLog)}
   }
   const U=exactNum/W**3,B=R*U,kmin=Math.min(...rs.map(kap));
   near(maskMass,1,"generative law mass");near(expectedAll,sumColl,"all-equal identity");near(kl+k*log2-postEnt,2*f,"KL chain identity");stats.entropyIdentities+=3;
   check(postEnt<=expectedAll*log2+tol,"posterior entropy support");
   check(-Math.log(U)<=kl+tol,"support relative entropy");
   check(Delta<=Math.log(B)+tol,"diagonal entropy bound");
   check(Math.log(B)+tol>=d+log2*(k-sumColl),"distribution-sensitive bound");
   check(Math.log(B)+tol>=log2*(k-rs.reduce((a,b)=>a+1/b,0))/(1+2*log2/kmin),"universal entropy bound");
   stats.finalBounds+=5;stats.laws++;
  }
 }
 return stats;
}
console.log(JSON.stringify(verify(),null,2));
