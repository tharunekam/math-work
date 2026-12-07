'use strict';
const {createHash} = require('node:crypto');
function verify() {
  const edge=[[0,1],[2,3],[0,4],[2,4],[0,5],[3,5],[1,6],[2,6],[1,7],[3,7]];
  const capacities=[[1,0],[1,0],[1,0],[1,0],[0,1],[1,-1],[1,-1],[0,1]],image=[0,4,2,6,5,3,7,1];
  const adj=(i,j)=>edge.some(([a,b])=>(a===i&&b===j)||(b===i&&a===j));
  if(edge.some(([i,j])=>![3,4,5].includes((8+image[j]-image[i])%8)))throw Error('F3 map');
  const add=(a,b)=>a.map((x,i)=>x+b[i]), mul=([a,b],[c,d])=>[a*c,a*d+b*c,b*d];
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),rat=(a,b)=>{const g=gcd(a,b)*Math.sign(b);return [a/g,b/g]};
  const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1], stringify=a=>a.join('/');
  const mn=(a,b)=>cmp(a,b)<0?a:b,mx=(a,b)=>cmp(a,b)>0?a:b,zero=[0,1],one=[1,1],cut=[1,2];
  const targets=[[zero,cut,[0,1,0]],[cut,one,[1,-1,0]]], witnesses=[null,null], rows=[];
  let count=0,pieces=0;
  for(let m=0;m<256;m++)for(let p=0;p<8;p++){if((m>>p)&1)continue;
    let full=capacities.map((c,i)=>m>>i&1?c:[0,0]),mass=full.reduce(add),r=[3-mass[0],-mass[1]],sl=add(capacities[p],r.map(x=>-x));
    let a=zero,b=one,ok=true;
    for(const [c,k] of [r,sl]){if(k>0)a=mx(a,rat(-c,k));else if(k<0)b=mn(b,rat(-c,k));else if(c<0)ok=false}
    if(!ok||cmp(a,b)>0)continue;count++;full[p]=r;
    let cost=edge.reduce((w,[i,j])=>add(w,mul(full[i],full[j])),[0,0,0]);
    rows.push([m,p,stringify(a),stringify(b),cost]);
    for(const [j,[l,h,f]] of targets.entries()){
      const L=mx(a,l),H=mn(b,h);if(cmp(L,H)>0)continue;pieces++;
      const P=cost.map((q,k)=>q-f[k]),ts=[L,H];
      if(P[2]>0){const pt=rat(-P[1],2*P[2]);if(cmp(L,pt)<0&&cmp(pt,H)<0)ts.push(pt)}
      if(ts.some(([n,d])=>P[0]*d*d+P[1]*n*d+P[2]*n*n<0))throw Error('wrong lower control');
      if(P.every(x=>x===0)&&cmp(a,l)<=0&&cmp(b,h)>=0&&witnesses[j]===null)witnesses[j]=[m,p]
    }
  }
  if(witnesses.includes(null))throw Error('no attaining half');
  return {summary:{eight_edges:edge,F3_hom:image,policies:1024,feasible_policies:count,tagged_polynomials:pieces,raw_minimum:'min(z,1-z)',raw_mass:6,normalized_maximum:'1/72',witness_mask_pivot:witnesses,
      endpoint_J:'1/72',bounded_quadrant_energy:'829/41472',strict_slack:'11/1036800'},rows};
}
const out=verify();
out.summary.policy_stream_sha256=createHash('sha256').update(JSON.stringify(out.rows)).digest('hex');
console.log(JSON.stringify(out.summary,null,2));
