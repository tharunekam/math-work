'use strict';
const B=require('../four-six-ruler/observer-bank.js'),D=require('../four-six-ruler/double-seed-projection.js'),F=require('../centered-square/full-seed.js');
function verify(){const {sub,mul,sq,sc}=F,O=[1n],zero=[],a=[0n,1n],b=D.pack([[],[1n]]),A=sq(a),B2=sq(b),am=sq(sub(a,O)),bm=sq(sub(b,O));
 // Each row is the constant, t, c coefficient of one squared edge as a polynomial in a,b.
 const Q=[[O,zero,zero],[A,zero,zero],[am,zero,zero],[zero,O,zero],[zero,B2,zero],[zero,bm,zero],[O,O,[-2n]],[A,O,sc(a,-2)],[O,B2,sc(b,-2)],[A,B2,sc(mul(a,b),-2)]],rows=[];
 for(let i=0;i<10;i++)for(let j=0;j<i;j++){const v=Q[i].map((p,k)=>sub(p,Q[j][k])),content=v.reduce(D.gcd,[]);if(!content.length)throw Error('duplicate edge polynomial');rows.push({v,content,i,j});}
 let coprime=0,common=0;const guards=[a,sub(a,O),b,sub(b,O)];
 for(let i=0;i<45;i++)for(let j=0;j<i;j++){const r=rows[i],s=rows[j],raw=D.gcd(r.content,s.content);let h=raw;for(const guard of guards)h=D.strip(h,guard);if(h.length>1)throw Error('shared nondegenerate factor in Q[a,b]');
  let proportional=false;if((r.v[1].length||r.v[2].length)&&(s.v[1].length||s.v[2].length)){proportional=true;for(let x=0;x<3;x++)for(let y=0;y<x;y++)if(sub(mul(r.v[x],s.v[y]),mul(r.v[y],s.v[x])).length)proportional=false;}
  if(proportional&&(r.v[0].length||r.v[2].length||s.v[0].length||s.v[2].length))throw Error('shared nondegenerate linear factor in t,c');
  if(raw.length>1||proportional)common++;else coprime++;}
 return {pinEdges:10,edgeEqualityPolynomials:rows.length,distinctPairs:coprime+common,coprime,commonOnlyOnDegeneratePins:common,invalidFactors:['a','a-1','b','b-1','t'],nondegenerateShapeTranscendenceDegreeAtMost:2};}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));