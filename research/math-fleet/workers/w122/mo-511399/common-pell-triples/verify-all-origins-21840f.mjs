import fs from 'node:fs';
import assert from 'node:assert/strict';
import common from '../cremona-origins/common-origin-gcd.cjs';
import charts from '../cremona-origins/cremona-origin-census.cjs';
import {sqrtFloor as isqrt,ellipticRatios,latticeLower} from '../sadowski-special-fibers/archimedean_tools.mjs';
const {gcd,rational,compatibleSubsets}=common,{fiveCharts}=charts,rat=rational;
function plus([n,d],[m,e]){return rat(n*e+m*d,d*e);}
function minus([n,d],[m,e]){return rat(n*e-m*d,d*e);}
function times([n,d],[m,e]){return rat(n*m,d*e);}
function over([n,d],[m,e]){return rat(n*e,d*m);}
function heightWitness(){const A=-229n,B=13000n,C=0n, bound=10n**9n;
 const results=[];for(const x of [130n,90n,13n]){let n=x,d=1n;
 for(let j=0;j<6;j++){const f=n**4n-2n*B*n*n*d*d+B*B*d**4n,g=4n*n*d*(n*n+A*n*d+B*d*d),v=gcd(f,g);n=f/v;d=g/v;if(d<0n){d=-d;n=-n;}}
 const height=(n<0n?-n:n)>d?(n<0n?-n:n):d;results.push([String(x),height.toString(2).length]);}
 return results;}
function entire21840(limit){
 const roots=[0n,104n,125n],A=-229n,B=13000n;
 function plusQ(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;let slope;
  if(x[0]*u[1]===u[0]*x[1]){if(y[0]*v[1]+v[0]*y[1]===0n)return null;
   slope=over(plus(plus(times(rat(3n),times(x,x)),times(rat(2n*A),x)),rat(B)),times(rat(2n),y));}
  else slope=over(minus(v,y),minus(u,x));const z=minus(minus(minus(times(slope,slope),rat(A)),x),u);
  return [z,minus(times(slope,minus(x,z)),y)];}
 const gs=[[rat(130n),rat(130n)],[rat(90n),rat(210n)]];
 const powers=gs.map(P=>{const v=[null];for(let i=1;i<=limit;i++)v.push(plusQ(v[i-1],P));return v;});
 const pt=(a,i)=>{const p=powers[a][Math.abs(i)];return !p||i>=0?p:[p[0],rat(-p[1][0],p[1][1])];};
 const vals=new Map(),src=[];let nonzero=0;for(let i=0;i<=limit;i++)for(let j=(i? -limit:0);j<=limit;j++){
  const P=plusQ(pt(0,i),pt(1,j));for(let k=-1;k<3;k++){let x=P?.[0];if(k>=0){
   if(!x)x=rat(roots[k]);else{const [n,d]=x,e=roots[k],t=n-e*d;if(!t)x=null;else x=rat(e*t+d*(e-roots[(k+1)%3])*(e-roots[(k+2)%3]),t);}}
   if(!x)continue;const [n,d]=x;nonzero++;if(n<=250n*d||2625n*d*d>=104n*n)continue;
   if(vals.has(String(x)))throw Error('duplicate');vals.set(String(x),x);src.push([i,j,k,...x.map(String)]);}}
 const pool={roots,values:[...vals.values()]};const c=compatibleSubsets(pool,6);return {limit,nonzero,eligible:src,subsets:c.counts,charts:fiveCharts(pool)};
}
function everyChart(eligible) {
 const rows=new Map();let quotients=0,passingRatios=0,squareTriples=0;
 for(const arr of eligible){const n=BigInt(arr[3]),d=BigInt(arr[4]);for(let k=2n;k*125n*d<n;k++){
   quotients++;const d1=n-104n*d*k,v1=k*(n-104n*d);if(v1%d1)continue;
   const d2=n-125n*d*k,v2=k*(n-125n*d);if(v2%d2)continue;passingRatios++;
   const j=v1/d1,l=v2/d2,rad=k*j*l,y=isqrt(rad);if(y*y!==rad)continue;squareTriples++;
   const x=gcd(gcd(k-1n,j-1n),l-1n),abc=[k-1n,j-1n,l-1n].map(v=>v/x),key=String(abc);
   if(!(0n<abc[0]&&abc[0]<abc[1]&&abc[1]<abc[2]))throw Error("unordered slopes");
   const origin=rational(n,d*k);let r=rows.get(key);
   if(!r){r={abc:abc.map(String),origin:origin.map(String),positive:[]};rows.set(key,r);}
   if(String(r.origin)!==String(origin))throw Error("inconsistent origins");r.positive.push([x,y].map(String));
 }}
 const result=[...rows.values()];for(const r of result)r.positive.sort((a,b)=>Number(BigInt(a[0])-BigInt(b[0])));
 return {quotients,passingRatios,squareTriples,rows:result};}
function verify21840(){
 const bits=heightWitness();const bounds=[[357n,367n],[519n,529n],[1199n,1210n]];
 for(let i=0;i<3;i++){const b=BigInt(bits[i][1]);const B=24576n*10000n;
  const lower=3n*(b-1n)*6931n-157n*10000n,upper=3n*b*6932n+21n*10000n;
  if(lower*1000n<=B*bounds[i][0]||upper*1000n>=B*bounds[i][1])throw Error('height enclosure');}
 const a=rat(-13441n,3n),b=rat(27n*104272n-9n*4480n-2n,27n);
 const t=times(rat(4n),times(a,times(a,a))),j=over(times(rat(1728n),t),plus(t,times(rat(27n),times(b,b))));
 if(j.some(x=>(x<0n?-x:x)>=10n**25n))throw Error('j bound');
 const angles=ellipticRatios({coefficients:['1','5','26'],points:[['0','130'],['-40','210']]},510,1),S=10n**510n;
 if(angles.period[0]*5n<=2n*S)throw Error('period lower bound');
 const runs=[[465,150],[11,2]].map(q=>latticeLower(angles,...q));
 const final=entire21840(18),normalizations=everyChart(final.eligible);
 for(const r of normalizations.rows){const [a,b,c]=r.abc.map(BigInt);for(const [mark,root]of r.positive){const x=BigInt(mark),y=BigInt(root);if((1n+a*x)*(1n+b*x)*(1n+c*x)!==y*y)throw Error('original square');}}
 return {minimalModel:[0,-1,0,-4480,104272],generators:[[54,130],[14,210]],torsion:[[28,0],[49,0]],heightNumeratorBits:bits,jInvariant:j.map(String),precision:510,
  scaledPeriod:angles.period.map(String),scaledRatios:angles.theta.map(r=>r.map(String)),lattice:runs,group:final,normalizations};
}
const result=verify21840();
assert.deepEqual(result,JSON.parse(fs.readFileSync(new URL('all-origins-21840f.json',import.meta.url),'utf8')));
console.log('Verified both positive primitive models in the full rational isogeny class.');
