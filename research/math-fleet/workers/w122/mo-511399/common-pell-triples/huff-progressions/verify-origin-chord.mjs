import assert from 'node:assert/strict';
const hits=[];for(let c=3;c<=33;c++)for(let b=2;b<c;b++)for(let a=1;a<b;a++)for(let x=1;x<=2;x++)for(let z=x;z<=2;z++){
 const A=a*b*c,h=a+b+c,S=a*b+a*c+b*c;if((A*x*z-h)**2!==4*(A*(x+z)+S))continue;
 const m=(h-A*x*z)/2,y=1+m*x,Y=1+m*z;assert(y*y===(1+a*x)*(1+b*x)*(1+c*x));assert(Y*Y===(1+a*z)*(1+b*z)*(1+c*z));hits.push([a,b,c,x,z,m,y,Y]);}
assert.deepEqual(hits,[[1,4,9,1,1,-11,-10,-10]]);console.log(JSON.stringify(hits));
