'use strict';
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const word='000012212134546010012221006454345643';
function chart(){
 const D=[3n,0n,1n],X=[3n,-6n,1n],Y=[9n,0n,-3n],s=pp.scale,a=pp.add,minus=pp.sub,neg=pp.neg,square=p=>pp.mul(p,p);
 const points=[[s(D,2),[]],[s(X,2),s(Y,2)],[neg(D),s(D,3)],[neg(D),s(D,-3)],[s(X,2),s(Y,-2)],[neg(a(X,Y)),minus(s(X,3),Y)],[minus(Y,X),a(s(X,3),Y)],[minus(Y,X),neg(a(s(X,3),Y))],[neg(a(X,Y)),minus(Y,s(X,3))]];
 const palette=[s(square(D),36),s(pp.mul(D,square([-3n,1n])),36),s(pp.mul(D,square([-1n,1n])),108),s(square([-3n,0n,1n]),144),s(pp.mul(D,[3n,-3n,1n]),144),s(pp.mul([0n,0n,1n],square([-3n,1n])),144),s(square([-1n,1n]),1296)];
 return {word,D,X,Y,points,palette};
}
function verify(){
 const result=chart(),{points,palette}=result,square=p=>pp.mul(p,p);
 const norm=p=>pp.add(pp.scale(square(p[0]),3),square(p[1]));
 let k=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
  const distance=norm([pp.sub(points[i][0],points[j][0]),pp.sub(points[i][1],points[j][1])]);
  if(pp.sub(distance,palette[Number(word[k++])]).length)throw Error('chart distance mismatch '+i+','+j);
 }
 const six=[1,4,5,6,7,8],radius=norm(points[1]);
 for(const i of six)if(pp.sub(norm(points[i]),radius).length)throw Error('six-point radius mismatch');
 const evaluate=(p,t)=>p.reduceRight((value,c)=>value*t+c,0n),sample=palette.map(p=>evaluate(p,2n));
 if(new Set(sample.map(String)).size!==7||sample.some(v=>v<=0n))throw Error('invalid sample');
 const A=Array.from({length:9},()=>Array(9).fill(-1));k=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)A[i][j]=A[j][i]=Number(word[k++]);
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){let mask=0;for(let i=0;i<9;i++)if(i!==a&&i!==b)for(let j=i+1;j<9;j++)if(j!==a&&j!==b)mask|=1<<A[i][j];if(mask!==127)throw Error('seven-site palette lost');}
 return {word,metric:[3,1],D:result.D.map(String),X:result.X.map(String),Y:result.Y.map(String),points:points.map(p=>p.map(v=>v.map(String))),palette:palette.map(v=>v.map(String)),distanceIdentities:36,sevenSitePalettes:36,concyclicSites:six,sampleParameter:2,sampleSquaredLengths:sample.map(String)};
}
module.exports={chart,verify};
if(require.main===module)console.log(JSON.stringify(verify()));
