'use strict';
function count(pts,triangular){const D=pts.map(([a,b])=>pts.map(([c,e])=>(a-c)**2+(b-e)**2+(triangular?(a-c)*(b-e):0)));
 const R={sets:0,doubleStars:0,pendantExcessAtLeastThree:0,largestExcess:0,maxOverlap:0,boundFailures:0,inactivityFailures:0,overlapFailures:0,tight:0};for(let m=0;m<1<<pts.length;m++){const V=[];for(let q=m;q;q&=q-1)V.push(31-Math.clz32(q&-q));const n=V.length;if(n<4)continue;R.sets++;
 let big=0,L=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const t=D[V[i]][V[j]];if(t>big){L=big;big=t;}else if(t<big&&t>L)L=t;}if(!L)continue;const E=[];let eL=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=V[i],b=V[j],t=D[a][b];if(t===big)E.push([a,b]);if(t===L)eL++;}
 for(const [o,p]of E){if(E.some(e=>!e.includes(o)&&!e.includes(p)))continue;const B=V.filter(x=>x!==o&&x!==p),X=B.filter(x=>D[o][x]===big),Y=B.filter(x=>D[p][x]===big);if(!X.length||!Y.length||X.some(x=>Y.includes(x)))continue;
 const S=B.filter(x=>D[o][x]===L),T=B.filter(x=>D[p][x]===L),interior=(v,a,b)=>{const dx=pts[b][0]-pts[a][0],dy=pts[b][1]-pts[a][1],h=x=>dx*(pts[x][1]-pts[a][1])-dy*(pts[x][0]-pts[a][0]);return v.slice().sort((i,j)=>h(i)-h(j)).slice(1,-1);};
 const I=[...interior(X,o,p),...interior(S,o,p)],J=[...interior(Y,p,o),...interior(T,p,o)],over=I.filter(x=>J.includes(x)),excess=Math.max(X.length-2,0)+Math.max(Y.length-2,0);
 const cap=n-2+Math.min(S.length,2)+Math.min(T.length,2)-excess+Number(S.length>=3&&T.length>=3);
 R.doubleStars++;R.pendantExcessAtLeastThree+=excess>=3;R.largestExcess=Math.max(R.largestExcess,excess);R.maxOverlap=Math.max(R.maxOverlap,over.length);
 R.boundFailures+=eL>cap;R.tight+=eL===cap;R.inactivityFailures+=I.concat(J).some(x=>B.some(y=>D[x][y]===L));R.overlapFailures+=over.length>1||over.some(x=>D[x][o]!==L||D[x][p]!==L);
 }}return R;}
const grid=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]),fan=[[0,0],[65,0],[63,16],[60,25],[56,33],[52,39],[39,52],[2,16],[5,25],[9,33],[13,39],[26,52],[31,16],[32,27],[30,45]];
function run(){return {square:count(grid,false),triangular:count(grid,true),oppositeFans:count(fan,false)};}module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
