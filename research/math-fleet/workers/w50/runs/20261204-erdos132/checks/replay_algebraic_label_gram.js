// Exact BigInt replay of the division-free arbitrary-anchor Gram formulas.
const check = (ok, tag) => { if (!ok) throw Error(tag); };
const sq=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n;
const area=(a,b,i)=>(b[0]-a[0])*(i[1]-a[1])-(b[1]-a[1])*(i[0]-a[0]);
let sites=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)sites.push([BigInt(x),BigInt(y)]);
let configurations=0,gramChecks=0,scaledChecks=0,collinear=0,pivotCases=0,nonsquareAnchors=0;
for(let a of sites)for(let b of sites){
  let d=sq(a,b);if(!d)continue;
  let ns=true;for(let i=0n;i*i<=d;i++)if(i*i===d)ns=false;
  for(let c of sites)for(let e of sites){
    let P=[a,b,c,e],D=P.map(x=>P.map(y=>sq(x,y))),M=P.map((_,i)=>d+D[0][i]-D[1][i]);
    let G=P.map((_,i)=>P.map((_,j)=>2n*d*(D[0][i]+D[0][j]-D[i][j])-M[i]*M[j]));
    configurations++;if(ns)nonsquareAnchors++;
    let t=G.findIndex((row,i)=>row[i]>0n);
    if(t<0)collinear++;else pivotCases++;
    for(let i=0;i<4;i++)for(let j=0;j<4;j++){
      check(G[i][j]===4n*area(a,b,P[i])*area(a,b,P[j]),"gram");gramChecks++;
      let x=(M[i]-M[j])**2n;
      if(t<0)check(G[i][j]===0n && x===4n*d*D[i][j],"collinear");
      else{
        let v=G[t][t];check(G[i][j]*v===G[i][t]*G[j][t],"minor");
        check(v*x+(G[i][t]-G[j][t])**2n===v*4n*d*D[i][j],"scaled");
      }
      scaledChecks++;
    }
  }
}
console.log(JSON.stringify({configurations,gramChecks,scaledChecks,collinear,pivotCases,nonsquareAnchors,failures:0},null,2));
