function auditFlatDirections(){
  const sum=a=>a.reduce((s,x)=>s+x,0);
  let matrices=0,directions=0,zeroQuadratic=0,nonzeroQuadratic=0,negativeQuadratic=0,negativeParallelogram=0,zeroFirstDerivative=0;
  for(const [n,m,limit] of [[3,3,512],[4,3,521]])for(let id=0;id<limit;id++){
    matrices++;const word=n===3?id:(id*347+137)%4096;
    const arc=(i,j)=>Boolean(word&(1<<(m*i+j)));
    const p=Array.from({length:n},(_,i)=>20*(1+(id+3*i)%3)),q=Array.from({length:m},(_,j)=>20*(1+(2*id+j)%3));
    const ma=Array.from({length:n},()=>Array(n).fill(0)),faces=new Map;
    for(let i=0;i<n;i++)for(let k=i+1;k<n;k++)for(let j=0;j<m;j++)for(let l=j+1;l<m;l++){
      if(arc(i,j)!==arc(k,l)||arc(i,l)!==arc(k,j)||arc(i,j)===arc(i,l))continue;
      let quartet=[i,k,n+j,n+l],t=(id+i+3*k+5*j+7*l)%4;quartet.splice(t,1);faces.set(quartet.join(","),quartet);
    }
    const F=[...faces.values()];for(const f of F)if(f[1]<n)ma[f[0]][f[1]]+=q[f[2]-n];
    const outA=p.map((_,i)=>sum(q.map((v,j)=>arc(i,j)?v:0)));
    const outB=q.map((_,j)=>sum(p.map((v,i)=>arc(i,j)?0:v)));
    for(const threshold of [20,40,60,80,100]){
      const weak=outB.map(z=>z<=threshold);
      const objective=weights=>3*(sum(weights.map((v,i)=>v*Math.max(0,threshold-outA[i])**2))+
        sum(q.map((v,j)=>v*Math.max(0,threshold-sum(weights.map((a,i)=>arc(i,j)?0:a)))**2)))+
        8*sum(F.map(f=>f.reduce((s,k)=>s*(k<n?weights[k]:q[k-n]),1)));
      const base=objective(p);
      for(let index=1;index<3**n;index++){
        let d=index,h=p.map(()=>{let x=d%3;d=Math.floor(d/3);return x===2?-1:x;});
        if(h.find(v=>v)!==1||weak.some((b,j)=>b&&sum(h.map((z,i)=>arc(i,j)?0:z))!==0))continue;
        const pos=objective(p.map((v,i)=>v+h[i])),neg=objective(p.map((v,i)=>v-h[i]));
        const quadratic=sum(h.map((v,i)=>sum(h.map((w,j)=>ma[i][j]*v*w))));
        if(pos+neg-2*base!==16*quadratic)throw Error("finite second variation");
        directions++;if(quadratic===0)zeroQuadratic++;else nonzeroQuadratic++;
        if(pos===neg)zeroFirstDerivative++;
        if(quadratic<0){negativeQuadratic++;if(n===4&&h.every(Boolean)&&sum(h)===0)negativeParallelogram++;}
      }
    }
  }
  return {matrices,directions,zeroQuadratic,nonzeroQuadratic,negativeQuadratic,negativeParallelogram,zeroFirstDerivative};
}
console.log(JSON.stringify(auditFlatDirections(),null,2));
