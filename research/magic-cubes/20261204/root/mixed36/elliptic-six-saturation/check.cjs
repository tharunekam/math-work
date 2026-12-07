"use strict";

const R=16889935468;
const mod=(a,p)=>(a%p+p)%p;
function power(a,k,p){let z=1;while(k){if(k%2)z=z*a%p;a=a*a%p;k=Math.floor(k/2);}return z;}
function add(P,Q,p){
  if(!P)return Q;if(!Q)return P;
  const [x,y]=P,[u,v]=Q;
  if(x===u&&mod(y+v,p)===0)return null;
  const m=x===u?mod(3*x*x*power(2*y%p,p-2,p),p):mod((v-y)*power(mod(u-x,p),p-2,p),p);
  const z=mod(m*m-x-u,p);return [z,mod(m*(x-z)-y,p)];
}
function mult(n,P,p){let A=null;while(n){if(n%2)A=add(A,P,p);P=add(P,P,p);n=Math.floor(n/2);}return A;}
function reduction(h,p,e,tests){
  const d=mod(e-h,p), b=mod(-h*(e*e%p)*(d*d%p*d%p),p);
  if((e**3-R)%p||!b)throw Error("bad embedding");
  const P=[mod(e*d,p),mod(e*d*d,p)],sq=Array.from({length:p},()=>[]);
  for(let y=0;y<p;y++)sq[y*y%p].push(y);
  const pts=[null];for(let x=0;x<p;x++)for(const y of sq[(x*x%p*x+b)%p])pts.push([x,y]);
  if(!pts.some(t=>t&&t[0]===P[0]&&t[1]===P[1]))throw Error("marked point");
  const probes=tests.map(ell=>{let pre=0,kernel=0;for(const t of pts){
    const z=mult(ell,t,p);if(!z)kernel++;else if(z[0]===P[0]&&z[1]===P[1])pre++;
  }return {ell,kernel,markedPreimages:pre};});
  return {h,p,eta:e,groupOrder:pts.length,marked:P,probes};
}
const rows=[];
for(const [h,p,roots,tests] of [[57,1117,[545,614,1075],[3,13]],[868,613,[26,123,464],[3,7]],
  [57,37,[13],[]],[868,37,[13],[]],[57,11,[10],[]],[868,5,[2],[]]])
  for(const e of roots)rows.push(reduction(h,p,e,tests));
console.log(JSON.stringify(rows,null,2));
