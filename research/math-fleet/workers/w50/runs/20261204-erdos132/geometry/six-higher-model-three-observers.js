'use strict';
function modelThreeRecords(Pencil){const hues=[[1,0],[2,0],[0,1],[-1,1],[-2,1],[1,1],[2,1]],K=Pencil({H:hues,relative:[[-1,1],[0,1],[1,1]]}),{D,sub,add,mul,mon,m,one}=K;
 const row=z=>({word:['row',...z]}),ax=(a,b,i,j)=>({word:['axis',a,b,i,j]});const records=[];for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++)records.push(row([i,j,k]));
 const axes=new Map();for(const [a,b] of [[0,0],[0,1],[1,0]]){const e=a+b,Q=[e,1],pins=[];for(let t=0;t<3;t++)for(let s=0;s<2;s++){if(s===0&&t===a||s===1&&t===b)continue;pins.push([t,s]);}
 const groups=[];for(const p of pins){if(groups.some(z=>z[0]+p[0]===e&&z[1]+p[1]===1))continue;groups.push(p);}
 if(groups.length<3)throw Error('not enough remaining projection levels');axes.set(a+','+b,{Q,groups});
 for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i!==j)records.push(ax(a,b,i,j));}
 function build(w){if(w[0]==='row'){const z=K.build(w[1],w[2],w[3]),g=z.tests,options=[g.flat()];for(const [i,j] of [[0,1],[0,2],[1,2]])options.push([...g[i],...g[j],sub(g[i][0],g[j][0])]);
 const central=sub(z.Y,mon(z.Z,0,1));return {r:z.r,off:z.off,central,options};}
 const [,a,b,i,j]=w,{Q,groups}=axes.get(a+','+b),projection=([c,d])=>add(m(-c,-d),m(c-Q[0],d-Q[1])),A=projection(groups[0]),G=projection(groups[1]),M=sub(A,G),Y=sub(D[j],D[i]),B=add(mul(M,D[i]),mul(Y,A)),QM=mon(M,...Q);
 const r=sub(mul(Y,Y),mul(QM,sub(B,M))),off=sub(B,add(M,M)),options=groups.slice(2).map(p=>D.map(h=>sub(sub(B,mul(Y,projection(p))),mul(M,h))));
 return {r,off,central:one,options};}
 return {K,hues,records,axes,build};}

module.exports={modelThreeRecords};
