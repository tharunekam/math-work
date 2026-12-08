'use strict';
function data(a,b,T,C,D,supplied=null){[a,b,T,C,D]=[a,b,T,C,D].map(BigInt);const pins=[[0n,0n],[1n,0n],[a,0n],[0n,1n],[0n,b]],dist=([x,y])=>D*x*x+T*y*y+2n*C*x*y,rho=pins.map(dist),labels=[];
 const edges=[[0,1],[0,2],[1,2],[0,3],[0,4],[3,4],[1,3],[2,3],[1,4],[2,4]];for(const [i,j]of edges){const d=dist(pins[i].map((n,k)=>n-pins[j][k]));if(!labels.includes(d))labels.push(d);}
 if(supplied)labels.splice(0,labels.length,...supplied);if((labels.length!==7&&labels.length!==6)||D*T<=C*C)throw Error('sample shape is not a positive seven-label stratum');const banks=[];
 for(let mask=0;mask<32;mask++){const rows=[];for(let j=0;j<5;j++)for(let i=0;i<j;i++)if(((mask>>i)&1)===((mask>>j)&1))rows.push([i,j,pins[j][0]-pins[i][0],pins[j][1]-pins[i][1]]);
  let used;for(let i=0;i<rows.length&&!used;i++)for(let j=0;j<i;j++){const A=rows[i],B=rows[j],det=A[2]*B[3]-A[3]*B[2];if(det){used=[A,B,det];break;}}if(!used)throw Error('two colors on five pins cannot suppress every projection difference');banks.push(used);}
 return {pins,rho,labels,banks,T,C,D};}
function solve(s,w){const {pins,rho,labels,banks,T,C,D}=s;let mask=0;for(let j=0;j<5;j++)if(w[j]===s.labels.length)mask|=1<<j;const [A,B,g]=banks[mask];
 const rhs=([i,j])=>rho[j]-rho[i]-(w[i]===s.labels.length?0n:labels[w[j]]-labels[w[i]]),p=rhs(A),q=rhs(B),x=p*B[3]-A[3]*q,y=A[2]*q-p*B[2],h=4n*(D*T-C*C)*g*g,n=T*x*x+D*y*y-2n*C*x*y;let fresh;
 for(let i=0;i<5;i++){const v=n+rho[i]*h-(pins[i][0]*x+pins[i][1]*y)*(h/g);if(w[i]!==s.labels.length){if(v!==labels[w[i]]*h)return null;}else if(fresh===undefined)fresh=v;else if(v!==fresh)return null;}return {x,y,g,fresh,h};}
function sample(type,a,b,T,C,D){const z=data(a,b,T,C,D),words=[];for(let k=0;k<(z.labels.length+1)**5;k++){let h=k;const w=[];for(let j=0;j<5;j++){w.push(h%(z.labels.length+1));h=Math.floor(h/(z.labels.length+1));}const t=solve(z,w);if(t)words.push(k);}return {type,shape:[a,b,T,C,D],words};}
function run(){const groups=[[[ -1,3,2,0,1],[-1,4,5,0,1],[-1,-2,5,0,2]],[ [3,-2,4,1,4],[4,-3,7,-2,7],[-2,3,9,4,9]]];return groups.map((ss,i)=>{const sam=ss.map(p=>sample(i,...p)),list=sam[0].words.filter(k=>sam.every(t=>t.words.includes(k)));return {samples:sam.map(q=>({parameters:q.shape,accepted:q.words.length})),survivors:list};});}
module.exports={data,solve,sample,run};if(require.main===module)console.log(JSON.stringify(run()));
