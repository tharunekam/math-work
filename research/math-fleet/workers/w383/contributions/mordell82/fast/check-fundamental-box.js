'use strict';
function determinant(a,b,c) {
  const matrix=[[a,18*c,18*b],[b,a-3*c,18*c-3*b],[c,b,a-3*c]];
  const [[x,y,z],[u,v,w],[g,h,i]]=matrix;
  return x*(v*i-w*h)-y*(u*i-w*g)+z*(u*h-v*g);
}
let count=0,ones=[],adjugates=0;
for(let c=0;c<=8;c++)for(let j=0;j<3;j++)for(let l=-1;l<=1;l++){
  const a=8*c+l,b=2*c+j,A=(a-3*c)**2-18*b*c+3*b*b,B=-a*b+18*c*c,C=b*b-a*c+3*c*c;
  const n=determinant(a,b,c);
  if(a*A+18*(b*C+c*B)!==n||a*B+b*A-3*(b*C+c*B)+18*c*C!==0||a*C+b*B+c*A-3*c*C!==0)throw Error('adjugate');
  adjugates++;count++;if(n===1)ones.push([a,b,c]);
}
if(JSON.stringify(ones)!=='[[1,0,0]]'||count!==81)throw Error('box');
console.log(JSON.stringify({triples:count,norm_one:ones,adjugate_products:adjugates}));
