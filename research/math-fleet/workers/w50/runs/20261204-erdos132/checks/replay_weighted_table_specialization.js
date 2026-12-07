// Exhaustive exact rational-grid replay of denominator-cleared table descent.
// Coordinates are integer numerators, divided by H, and weight w is rational.
// d=H^2*denominator(w); all scaled distances are integral.
function run(){
  let cases=0, entries=0, comparisons=0, nonzeroPivots=0, zeroPivots=0;
  let marks=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)marks.push([BigInt(x),BigInt(y)]);
  for(let h=1n;h<=3n;h++)for(let num=1n;num<=5n;num++)for(let den=1n;den<=3n;den++)
    for(let p of marks)for(let q of marks){
      const d=h*h*den, P=[[0n,0n],[h,0n],p,q];
      const D=P.map(([x,y])=>P.map(([u,v])=>den*(x-u)**2n+num*(y-v)**2n));
      const X=D.map((_,i)=>d+D[0][i]-D[1][i]);
      const G=D.map((row,i)=>row.map((v,j)=>2n*d*(D[0][i]+D[0][j]-v)-X[i]*X[j]));
      const t=G.findIndex((row,i)=>row[i]>0n);
      const pivot=t<0?1n:G[t][t], Y=t<0?P.map(()=>0n):G.map(row=>row[t]);
      if(t<0)zeroPivots++;else nonzeroPivots++;
      const L=[];
      for(let i=0;i<4;i++)for(let j=0;j<4;j++){
        if(G[i][j]*pivot!==Y[i]*Y[j])throw Error("rank one");
        const lhs=pivot*(X[i]-X[j])**2n+(Y[i]-Y[j])**2n;
        if(lhs!==4n*d*pivot*D[i][j])throw Error("exact reconstruction");
        L.push([D[i][j],lhs]);entries++;
      }
      for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){
        if((L[i][0]<L[j][0])!==(L[i][1]<L[j][1])||
           (L[i][0]===L[j][0])!==(L[i][1]===L[j][1]))throw Error("profile");
        comparisons++;
      }
      cases++;
    }
  return {cases,entries,comparisons,nonzeroPivots,zeroPivots,failures:0};
}
if(typeof console!=="undefined")console.log(JSON.stringify(run()));
