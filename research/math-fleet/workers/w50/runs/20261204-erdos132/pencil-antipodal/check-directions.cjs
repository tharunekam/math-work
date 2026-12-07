function auditDirections(){
  const out={shells:0,pointCentreTests:0,rankCuts:0,nontrivialAngularCuts:0,saturatedAxes:0,
             maxShell:0,observedDirections:0};
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const dirs=[];
  for(let x=-5;x<=5;x++)for(let y=0;y<=5;y++)if((y>0||x>0)&&gcd(x,y)===1)dirs.push([x,y]);
  out.observedDirections=dirs.length;
  function test(x,label){if(!x)throw Error(label);}
  for(const radius of [5,13,25]){
    const reps=[];
    for(let x=-radius;x<=radius;x++)for(let y=0;y<=radius;y++)
      if((y>0||x>0)&&x*x+y*y===radius*radius)reps.push([x,y]);
    for(let mask=1;mask<2**reps.length;mask++){
      const C=[];
      for(let j=0;j<reps.length;j++)if((mask>>j)&1){
        const [x,y]=reps[j];C.push([12*x,12*y],[-12*x,-12*y]);
      }
      out.shells++;out.maxShell=Math.max(out.maxShell,C.length);
      const R=(12*radius)**2;
      const costs=[];
      for(const [vx,vy] of dirs){
        const vals=C.map(([x,y])=>(x-vx)**2+(y-vy)**2);
        const freq=new Map();for(const d of vals)freq.set(d,(freq.get(d)||0)+1);
        const larger=[...freq.keys()].filter(d=>d>R).length;
        const lower=[...freq.keys()].filter(d=>d<=R).length;
        test(freq.size<=2*larger,"opposite spectrum on circle");
        const ties=[...freq.values()].reduce((s,c)=>s+c*(c-1),0);
        test(ties===2*(C.length-freq.size),"actual collision pairs");
        if(C.length===4*larger){
          test([...freq.values()].every(n=>n===2),"reflection without fixed sites");
          out.saturatedAxes++;
        }
        costs.push(lower>0?larger:Infinity);out.pointCentreTests++;
      }
      for(let K=1;K<=C.length;K++){
        const n=costs.filter(r=>r<K).length;
        const demand=2*Math.max(0,C.length-2*(K-1));
        test(n*demand<=C.length*(C.length-1),"disjoint bisector directions");
        out.rankCuts++;if(n>0&&demand>0)out.nontrivialAngularCuts++;
      }
    }
  }
  return out;
}

console.log(JSON.stringify(auditDirections(),null,2));
