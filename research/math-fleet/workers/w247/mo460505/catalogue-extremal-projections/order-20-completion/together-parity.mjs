import assert from 'node:assert/strict';
function bhrMatrices(target){const T=[];for(let i=0;i<4;i++)for(let j=0;j<=i;j++)T.push(target[i][j]);T.push(9,9,9,3);const R=[];for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=4;c++){let d=6-a-b-c;if(d<0||d>1)continue;const r=[a,b,c,d],v=[];for(let i=0;i<4;i++)for(let j=0;j<=i;j++)v.push(i===j?r[i]*(r[i]-1)/2:r[i]*r[j]);v.push(...r);if(v.every((x,j)=>x<=T[j]))R.push([r,v]);}const V=[];function rec(s,L,x){if(x.length===5){if(L.every(q=>q===0))V.push(x.map(i=>R[i][0]));return;}for(let j=s;j<R.length;j++){const v=R[j][1];if(v.every((z,k)=>z<=L[k]))rec(j,L.map((z,k)=>z-v[k]),[...x,j]);}}rec(0,T,[]);return V;}
const mats=bhrMatrices([[6,0,0,0],[14,6,0,0],[14,14,6,0],[5,5,5,0]]);
const std=[[0,2,3,1],[2,2,2,0],[2,2,2,0],[2,3,0,1],[3,0,2,1]];
const flip=std.map(([a,b,c,d])=>[a,c,b,d]).sort((x,y)=>x.join(',').localeCompare(y.join(',')));
assert.deepEqual(mats,[std,flip]);
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<4;u++)for(let v=0;v<4;v++)for(let w=0;w<4;w++){
 let even=(a^u)^(a^v)^(b^u)^(b^v),odd=even^(a^w)^(b^w);
 assert.equal(even,0);assert.equal(odd,a^b);
}
assert.equal(1^2^3,0);assert(25*6>120);
console.log(JSON.stringify({matrices:mats.length,rectangleTests:4**5,forcedInvolutionPairs:25*6,availableFixedPairs:120}));
