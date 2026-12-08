// Exact integer finite regression. Run with node.
function replay(){
 const sub=(xs,k)=>k===0?[[]]:k>xs.length?[]:xs.flatMap((x,i)=>sub(xs.slice(i+1),k-1).map(s=>[x,...s]));
 const assert=(b)=>{if(!b)throw Error("exact count mismatch")};
 const row=[[null,0,1],[0,null,1],[1,0,null]], A=[[0,1,2],[3,4,5]], U=[0,1,2,3,4,5,6];
 let poolSubsetChecks=0, opt=[];
 for(let j=0;j<3;j++){let rr={};for(let i=0;i<3;i++)if(i!==j){let other=3-i-j,best=-1,witness=null;for(let P of sub(U,3))for(let Q of sub(U.filter(x=>!P.includes(x)),2)){let score=0;for(let [x,S,L] of [[i,P,3],[other,Q,2]])for(let B of sub(S,2)){poolSubsetChecks++;score+=(8-new Set([...A[row[x][j]],...B]).size)*(36/L**2)}if(score>best){best=score;witness={P,Q}}}rr[i]={score:best,...witness}}opt.push(rr)}
 let allRows=[];for(let i of [1,2])for(let j of [0,2])for(let k of [0,1]){let c=[i,j,k],n=c.reduce((s,x,y)=>s+opt[y][x].score,0),m=0;for(let x=0;x<3;x++)for(let y=x+1;y<3;y++)if(c[x]===y&&c[y]===x)m++;allRows.push({c,m,n,score2916:3*n+4*m})}
 assert(Math.max(...allRows.map(x=>x.score2916))===853);
 const choice=[1,0,0], P=[[0,1,2],[2,5,6],[2,5,6]], Q=[[3,4],[0,1],[3,4]];
 let direct=[],num=0,physicalMixedChecks=0,t=6,V=[0,1,2,3,4,5];for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){let S=choice[j]===i?P[j]:Q[j],L=S.length,count=0;for(let I of sub(V,2))for(let J of sub(V,3))for(let x=0;x<8;x++)for(let z of V){physicalMixedChecks++;let I2=I.map(v=>v%L),J3=J.map(v=>v%3);if(new Set(I2).size!==2||new Set(J3).size!==3)continue;if(x===7||(!A[row[i][j]].includes(x)&&!I2.map(l=>S[l]).includes(x)))count++}let score=sub(S,2).reduce((s,B)=>s+8-new Set([...A[row[i][j]],...B]).size,0)*(36/L**2);assert(count*972===score*t**6);direct.push({i,j,L,score,count});num+=score}
 let triple=0,physicalTripleChecks=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let I of sub(V,3))for(let J of sub(V,3)){physicalTripleChecks++;if(choice[i]===j&&choice[j]===i&&new Set(I.map(v=>v%3)).size===3&&new Set(J.map(v=>v%3)).size===3)triple++}assert(triple*729===t**6);assert(num===283);
 // Check balanced occupancies for every complete choice of the two group partners.
 let occupancyCases=0;
 for(let j=0;j<3;j++)for(let a=0;a<3;a++)for(let b=0;b<2;b++){let weights=[1,1,1,1,1,2];weights[a]++;weights[3+b]++;assert(weights.sort().join(",")==="1,1,1,2,2,2");let e=sub(weights,3).reduce((s,x)=>s+x.reduce((a,b)=>a*b,1),0);assert(e===63);occupancyCases++}
 // General overlap count: outside pool blocks of H elements per type, with shifted overlap.
 let generalCases=0,generalLabelPairs=0;
 for(let a=2;a<=4;a++)for(let b=2;b<=4;b++)for(let L=b;L<=5;L++)for(let M=a;M<=5;M++)for(let H=1;H<=2;H++)for(let J=1;J<=2;J++)for(let shift=0;shift<=L*H;shift++){
  let X=Array.from({length:L*H},(_,i)=>i),Y=Array.from({length:M*J},(_,i)=>shift+i),N=Math.max(L*H,shift+M*J)+2;
  let count=0, B=sub(Array.from({length:L},(_,i)=>i),b),C=sub(Array.from({length:M},(_,i)=>i),a);
  for(let s of B)for(let z of C){generalLabelPairs++;let bad=new Set([...X.filter((_,i)=>s.includes(Math.floor(i/H))),...Y.filter((_,i)=>z.includes(Math.floor(i/J)))]);count+=N-bad.size}
  let overlap=X.filter(x=>Y.includes(x)).length;assert(count*L*M===B.length*C.length*((N-b*H-a*J)*L*M+a*b*overlap));generalCases++;
 }
 return {status:"passed",method:"exact integer direct JavaScript execution; no compiler verdict",poolSubsetChecks,allRows,localOptima:opt,chosenWitness:{choice,P,Q},direct,physicalMixedChecks,physicalTripleChecks,physicalTripleCount:triple,occupancyCases,generalCases,generalLabelPairs,mixedGroupCoefficient:"283/972",tripleGroupCoefficient:"1/729",totalGroupCoefficient:"853/2916",limitingNumerator:"14817380/27",limitingDenominator:999990,lowerBound:"1481738/2699973"};
}
console.log(JSON.stringify(replay(),null,2));
