'use strict';
// Five circular pins from a regular hexagon or heptagon. A seed w=(x,y)
// contributes five distinct new squared lengths. Every remaining point has
// a five-letter word on exactly eight labels. Each affine dependence of pins
// imposes a linear condition on the lifted seed (1,x,y,x²+ky²).
function lowChordLiftModel(order, gap, prime=1009) {
  const mod = x => (x % prime + prime) % prime;
  function pow(a,n) {let b=1; for (; n; n=Math.floor(n/2),a=mod(a*a)) if(n%2)b=mod(b*a); return b;}
  const inv = a => {if (!mod(a)) throw Error('zero field denominator'); return pow(mod(a),prime-2);};
  const z = Array.from({length:prime-2},(_,i)=>i+2).find(t=>pow(t,order)===1 && Array.from({length:order-1},(_,i)=>i+1).every(j=>pow(t,j)!==1));
  if(!z)throw Error('missing primitive root');
  const u=mod(z+inv(z)), k=mod(4-u*u), sub=(a,b)=>a.map((x,i)=>mod(x-b[i]));
  const X=[2,u], Y=[0,1]; for(let i=2;i<order;i++){X.push(mod(u*X[i-1]-X[i-2]));Y.push(mod(u*Y[i-1]-Y[i-2]));}
  const pins=X.map((x,i)=>[x,Y[i]]).filter((_,i)=>i!==0&&(order===6||i!==gap));
  if(pins.length!==5)throw Error('wrong host');
  const labels=[1,2,3].map(j=>[mod(8-4*X[j]),0,0,0]).concat(pins.map(([x,y])=>[4,mod(-2*x),mod(-2*k*y),1]));
  const det=(a,b)=>mod(a[0]*b[1]-a[1]*b[0]), e1=sub(pins[1],pins[0]), e2=sub(pins[2],pins[0]), id=inv(det(e1,e2));
  const rows=pins.slice(3).map(p=>{const v=sub(p,pins[0]),b=mod(det(v,e2)*id),c=mod(det(e1,v)*id);return [mod(b+c-1),mod(-b),mod(-c),1];});
  function form(row,w) {return [0,1,2,3].map(j=>mod(row.reduce((s,c,i)=>s+c*labels[w[i]][j],0)));}
  function key(a) {const h=a.find(Boolean);return h?a.map(x=>mod(x*inv(h))).join(','):'';}
  return {prime,mod,pow,inv,k,u,pins,labels,rows,form,key,det};
}
function lowChordLiftWords(M) {
  const {rows,form,key}=M, tables=[0,1].map(h=>Array.from({length:4096},(_,i)=>{
    const w=[i>>9,(i>>6)&7,(i>>3)&7,i&7];return key(form(rows[h],w));}));
  let independent=0, constant=0;const univ=[],planes=new Map();
  for(let i=0;i<512;i++)for(let j=0;j<8;j++)for(let l=0;l<8;l++){
    const a=tables[0][8*i+j],b=tables[1][8*i+l];if(a&&b&&a!==b){independent++;continue;}
    const plane=a||b, w=(i*8+j)*8+l;
    if(!plane){univ.push(w);continue;}
    if(plane==='1,0,0,0'){constant++;continue;}
    if(!planes.has(plane))planes.set(plane,[]);planes.get(plane).push(w);
  }
  return {independent,constant,univ,planes};
}
module.exports={lowChordLiftModel,lowChordLiftWords};
