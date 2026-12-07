import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const seed=read('price-forest.json'),nb=blocks({sites:seed.sites},physicalAdj()).nb,n=nb.length;
const mass=v=>v.reduce((s,x)=>s+x,0),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function ordered(x,y){let s=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(nb[i]>>j&1)s+=x[i]*y[j];return s;}
function half(cap,code){
 assert.ok(Number.isSafeInteger(code)&&code>=0);const mask=Math.floor(code/(n+1)),p=code%(n+1);
 assert.ok(mask<2**n);
 const y=cap.map((v,i)=>(mask>>i&1)?2*v:0);
 if(p<n){assert.equal(mask>>p&1,0);y[p]=mass(cap)-mass(y);assert.ok(y[p]>0&&y[p]<2*cap[p]);}
 assert.equal(mass(y),mass(cap));assert.ok(y.every((v,i)=>v>=0&&v<=2*cap[i]));return y;
}
const tally={cones:0,segments:0,pentagon:0,positive_original_cross:0,two_midpoint_halves:0,individual_half_each_side:0};
for(let k=0;k<6;k++){
 const hull=read('all-sharp-cut-'+k+'.json'),policy=read('balanced-segment-policies-'+k+'.json');assert.equal(policy.length,hull.length);
 for(let at=0;at<hull.length;at++){
  const r=hull[at],V=r.vertices,Q=new Map(policy[at].map(([i,j,...codes])=>[i+','+j,codes]));
  assert.equal(Q.size,policy[at].length);tally.cones++;
  for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){
   tally.segments++;const v=V[i],w=V[j],s=mass(v),t=mass(w),x=r.labelsByVector[v.join(',')],z=r.labelsByVector[w.join(',')],u=v.map((a,b)=>a*t+w[b]*s),g=u.reduce(gcd,0),m=u.map(a=>a/g),d=mass(m);
   const parts=pentagonParts(m,nb),gap=8*s*t-25*(ordered(x[0],z[0])+ordered(x[1],z[1]));assert.ok(gap>=0);
   if(parts){for(const part of parts){assert.equal(5*mass(part.map(q=>v[q])),s);assert.equal(5*mass(part.map(q=>w[q])),t);}tally.pentagon++;continue;}
   if(gap>0){tally.positive_original_cross++;continue;}
   const key=i+','+j,codes=Q.get(key);assert.ok(codes);Q.delete(key);
   if(codes.length===2){
    const [a,b]=codes.map(code=>half(m,code));
    assert.ok(25*(ordered(a,a)+ordered(b,b))<8*d*d);
    for(const [point,lim] of [[x,s],[z,t]])assert.ok(25*(ordered(point[0],a)+ordered(point[1],b))<=8*lim*d);
    tally.two_midpoint_halves++;
   }else{
    assert.equal(codes.length,4);
    for(const [cap,S,first,last] of [[v,s,codes[0],codes[1]],[w,t,codes[2],codes[3]]]){
      const a=half(cap,first),b=half(m,last);
      assert.equal(25*ordered(a,a),4*S*S);assert.ok(25*ordered(b,b)<4*d*d);assert.ok(25*ordered(a,b)<=4*S*d);
    }
    tally.individual_half_each_side++;
   }
  }
  assert.equal(Q.size,0);
 }
}
assert.deepEqual(tally,{cones:238,segments:18089,pentagon:9132,positive_original_cross:2776,two_midpoint_halves:126,individual_half_each_side:6055});
console.log(JSON.stringify({node:process.version,...tally}));
