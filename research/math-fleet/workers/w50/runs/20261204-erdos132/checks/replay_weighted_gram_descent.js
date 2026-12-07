// Exact integer replay; no floating-point arithmetic or square roots.
function run() {
  let matrices=0, consistent=0, nonsquare=0, checked=0, tables=0, distances=0;
  for(let k=0;k<15625;k++){
    let v=[],q=k; for(let i=0;i<6;i++){v.push(q%5-2);q=Math.floor(q/5);}
    let [a,b,c,d,e,f]=v,G=[[a,b,c],[b,d,e],[c,e,f]];
    matrices++;
    let ok=G.every((row,i)=>row[i]>=0);
    for(let i=0;i<3;i++) for(let j=0;j<3;j++){
      ok &&= G[i][j]**2===G[i][i]*G[j][j];
      for(let t=0;t<3;t++) ok &&= G[i][j]*G[t][t]===G[i][t]*G[j][t];
    }
    // Independent candidate enumeration: positive pivot and cross-multiplied factor.
    let factor=G.every(row=>row.every(x=>x===0));
    for(let t=0;t<3;t++) if(G[t][t]>0){
      let w=G[t][t],y=G.map(row=>row[t]);
      let pass=G.every((row,i)=>row.every((x,j)=>x*w===y[i]*y[j]));
      factor ||=pass;
    }
    if(ok!==factor) throw Error('matrix criterion '+k);
    if(ok){consistent++;if(G.some((row,i)=>row[i]===2))nonsquare++;}
    checked++;
  }
  const sites=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)sites.push([x,y]);
  for(let w=1;w<=7;w++)for(const p of sites)for(const q of sites){
    const P=[[0,0],[1,0],p,q], D=P.map(([x,y])=>P.map(([u,v])=>(x-u)**2+w*(y-v)**2));
    // xmarks doubled, residual multiplied by four.
    const X=D.map((_,i)=>1+D[0][i]-D[1][i]);
    const G=D.map((row,i)=>row.map((d,j)=>2*(D[0][i]+D[0][j]-d)-X[i]*X[j]));
    const t=G.findIndex((row,i)=>row[i]>0);
    const weight=t<0?1:G[t][t], Y=t<0?P.map(()=>0):G.map(row=>row[t]);
    for(let i=0;i<4;i++)for(let j=0;j<4;j++){
      // 4*weight times reconstructed squared distance, avoiding division.
      const rec=weight*(X[i]-X[j])**2+(Y[i]-Y[j])**2;
      if(rec!==4*weight*D[i][j])throw Error('table descent');
      if((D[i][j]===0)!==(P[i][0]===P[j][0]&&P[i][1]===P[j][1]))throw Error('zero profile');
      distances++;
    }
    tables++;
  }
  return {matrices,consistent,nonsquare,checked,tables,distances,failures:0};
}
console.log(JSON.stringify(run(),null,2));
