// Exact original eight-site halves, colour costs, and first-order pentagon directions.
function replay(){
  const ck=(x,s)=>{if(!x)throw Error(s);};
  const sum=x=>x.reduce((a,b)=>a+b,0);
  const ok=(a,b)=>[1,4].includes((a-b+5)%5);
  const counts={eightSiteExamples:0,colourings:0,localMinima:0,nonzeroOptima:0,selectorTangents:0,extremeDirections:0};
  for(let k=8;k<=32;k++){
    // s=1/(5k), t=s^2, all site masses in units of 1/n.
    const n=125*k*k,w=25*k*k-1,small=25*k,t=5;
    const mass=[w-small,w-small,w,w,w,small,small,t],label=[0,1,2,3,4,0,1,-1];
    const edges=[];
    for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)
      if(ok(label[i],label[j])&&!(i===5&&j===6))edges.push([i,j]);
    edges.push([5,7],[6,7]);ck(sum(mass)===n,'unit mass');
    let best=Infinity,visited=0;
    for(let code=0;code<78125;code++){
      let v=code;const colours=[0];
      for(let i=1;i<8;i++){colours.push(v%5);v=Math.floor(v/5);}
      let z=0;for(const [i,j] of edges)if(!ok(colours[i],colours[j]))z+=mass[i]*mass[j];
      best=Math.min(best,z);visited++;
    }
    ck(best===small*t,'exact positive deletion minimum');counts.colourings+=visited;
    counts.eightSiteExamples++;counts.nonzeroOptima++;
    for(const q_num of [12498,12500,12502]){
      const q_den=25000,cap=mass.map(z=>z*q_den),target=n*q_num;
      let min=null;
      for(let mask=0;mask<256;mask++){
        const x=cap.map((n,i)=>mask>>i&1?n:0),left=target-sum(x);
        if(left<0)continue;
        const base=edges.reduce((z,[i,j])=>z+BigInt(x[i])*BigInt(x[j]),0n);
        if(left===0)min=min===null||base<min?base:min;
        for(let j=0;j<8;j++)if(!x[j]&&left>0&&left<=cap[j]){
          const d=sum(edges.map(([u,v])=>u===j?x[v]:v===j?x[u]:0));
          const cost=base+BigInt(left)*BigInt(d);min=min===null||cost<min?cost:min;
        }
      }
      const norm=BigInt(n*q_den)**2n;
      const deficit25=BigInt(5*q_num-2*q_den)*norm/BigInt(q_den)-25n*min;
      ck(deficit25>=0n,'physical local upper bound');
      // e≤s²+(5q+1)t/25−3t²/25 in this example.
      const rhs=BigInt(25*small*small)*BigInt(q_den)**2n+
        BigInt(5*q_num+q_den)*BigInt(t*n)*BigInt(q_den)-3n*BigInt(t*q_den)**2n;
      ck(deficit25<=rhs,'physical lower bound');counts.localMinima++;
    }
  }
  // At q=1/2 the rescaled class tangent y=z/(5 epsilon) has t=1/2.
  // On the nonedge 5-cycle: extrema y0=16/9 and y0=-8/3.
  for(const [v,den] of [[[16,-14,6,6,-14],9],[[-8,2,2,2,2],3]]){
    ck(sum(v)===0,'total mass');
    let max=-Infinity;
    for(let i=0;i<5;i++)for(const step of [1,4]){
      const z=v[i]+2*v[(i+step)%5];ck(z<=2*den,'extreme feasibility');
      max=Math.max(max,z);counts.selectorTangents++;
    }
    ck(max===2*den,'active tangent');counts.extremeDirections++;
  }
  return counts;
}
const result=replay();
console.log(JSON.stringify(result,null,2));
