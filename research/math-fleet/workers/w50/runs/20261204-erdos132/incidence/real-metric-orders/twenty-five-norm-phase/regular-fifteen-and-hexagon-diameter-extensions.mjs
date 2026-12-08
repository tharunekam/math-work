// Fixed regular-fifteen ordinary palette plus one unknown larger distance (two diameter-free anchors);
// or the full eight squared distances from the 19-site lattice hexagon (any two anchors).
import {I,add,sub,mul,div,sqrt} from "./matched-small-fixed-spectra.mjs";
const mode=process.argv[2],limit=Number(process.argv[3]||14),maxD=Number(process.argv[4]||11);
if(!["regular","hexagon","hexagon-nine","hexagon-nine-21"].includes(mode))throw Error("expected regular or hexagon");
const combined=process.argv[5]==="--combined",maxTwelve=process.argv[5]==="--max-twelve";
const nineHexagon=mode==="hexagon-nine"||mode==="hexagon-nine-21";
if((combined||maxTwelve)&&mode!=="hexagon"&&!nineHexagon)throw Error("combined mass uses the full fixed eight-colour palette");
const weight=k=>Number(maxTwelve?k===5:k===0||combined&&k===(nineHexagon?8:7));
const sq=x=>(x[0]<=0n&&x[1]>=0n?[0n,mul(x,x)[1]]:mul(x,x)),neg=x=>[-x[1],-x[0]],intersects=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
let palette;
if(mode==="regular"){
 const c36=div(add(I(1),sqrt(I(5))),I(4)),s36=sqrt(sub(I(1),mul(c36,c36)));
 const c24=div(add(c36,mul(sqrt(I(3)),s36)),I(2)),twoc=mul(I(2),c24),cos=[I(1),c24];
 for(let i=2;i<=7;i++)cos.push(sub(mul(twoc,cos.at(-1)),cos.at(-2)));
 const base=sub(I(2),twoc);palette=cos.slice(1).map((u,i)=>i?div(sub(I(2),mul(I(2),u)),base):I(1));
}else palette=(nineHexagon?[1,3,4,7,9,12,13,16,mode==="hexagon-nine-21"?21:19]:[1,3,4,7,9,12,13,16]).map(I);
const results={};
function expose(ai){
 const A=palette[ai],den=mul(I(4),A),X=[];
 for(let b=0;b<palette.length;b++)for(let c=0;c<palette.length;c++){
  const x=add(A,sub(palette[b],palette[c])),y=sqrt(sub(mul(den,palette[b]),sq(x)));if(!y)continue;
  X.push({x,y,short:weight(b)+weight(c)});if(y[1]>0n)X.push({x,y:neg(y),short:weight(b)+weight(c)});
 }
 const n=X.length,E=Array.from({length:n},()=>Array(n).fill(null)),groups=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const d=div(add(sq(sub(X[i].x,X[j].x)),sq(sub(X[i].y,X[j].y))),den),which=palette.flatMap((p,k)=>intersects(p,d)?[k]:[]);
  if(which.length>1)throw Error("ordinary palette values overlap");
  if(which.length)E[i][j]=E[j][i]={short:weight(which[0]),ordinary:true};
  else if(mode==="regular"&&d[1]>palette.at(-1)[0]){E[i][j]=E[j][i]={d};groups.push([j,i]);}
 }
 function search(seed,D){
  const allow=(i,j)=>{const e=E[i][j];return e&&(e.ordinary||(D&&intersects(e.d,D)));};
  const pool=[];for(let i=0;i<n;i++)if(!seed.includes(i)&&seed.every(j=>allow(i,j)))pool.push(i);
  function visit(path,P,short,diam){
   const m=2+path.length;if(m>=limit){const key=m+","+diam;if(results[key]===undefined||(maxTwelve?results[key]<short:results[key]>short))results[key]=short;}
   for(let a=0;a<P.length;a++){
    if(m+P.length-a<limit)break;const v=P[a];let delta=0,k=X[v].short;
    for(const u of path){const e=E[u][v];if(e.short)k++;if(!e.ordinary)delta++;}
    if(diam+delta>maxD)continue;
    visit([...path,v],P.slice(a+1).filter(u=>allow(u,v)),short+k,diam+delta);
   }
  }
  visit(seed,pool,weight(ai)+seed.reduce((a,j)=>a+X[j].short,0),D?1:0);
 }
 search([],null);for(const [a,b]of groups)search([a,b],E[a][b].d);
}
for(let a=0;a<palette.length;a++)expose(a);
console.log(JSON.stringify({mode,limit,maxD,[maxTwelve?"maximumSquareTwelve":combined?"minimumShortestPlusDiameter":"minimumShortest"]:results},null,2));
