'use strict';
const {functionField}=require('./function-field.js');
function pairHues(capture){
 const K=functionField(6,{t:capture.phase}),{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0);
 function read(s){const [a,b]=s.split(' / '),p=x=>x?K.P.parse(x.split(';')):[];return K.create(p(a),p(b));}
 const sources=capture.bank.grades.three.edgeSources,out=[],used=new Set();
 for(const shape of capture.bank.grades.three.crowded)for(const [x,y] of shape.edges){
  const tag=[x,y].sort().join('|');if(used.has(tag))continue;used.add(tag);
  const [a,b]=[sources[x],sources[y]];if(!a.quadratic||!b.quadratic)throw Error('expected two quadratic site records');
  const [f,g]=a.quadratic.map(read),[F0,G0]=b.quadratic.map(read),[h,c]=a.line.map(read),[k,e]=b.line.map(read);
  const scalar=t=>[t,Z,Z,Z],addv=(u,v)=>u.map((c,i)=>add(c,v[i])),subv=(u,v)=>u.map((c,i)=>sub(c,v[i]));
  const reduce=(i,f,g)=>i===0?[[0,O]]:i===1?[[1,O]]:[[0,sub(Z,f)],[1,sub(Z,g)]];
  function prod(A,B){const r=scalar(Z);for(let i=0;i<4;i++)for(let j=0;j<4;j++){const q=mul(A[i],B[j]);if(zero(q))continue;
   for(const [u,U] of reduce((i&1)+(j&1),f,g))for(const [v,V] of reduce((i>>1)+(j>>1),F0,G0))r[u+2*v]=add(r[u+2*v],mul(q,mul(U,V)));
  }return r;}
  const A=[Z,O,Z,Z],B=[Z,Z,O,Z],left=subv(A,B),right=subv(prod(subv(scalar(c),A),scalar(div(O,h))),prod(subv(scalar(e),B),scalar(div(O,k))));
  const D=prod(left,right),tr=[F(4),mul(F(-2),g),mul(F(-2),G0),mul(g,G0)],power=[],sums=[O];let V=scalar(O);
  for(let n=1;n<=4;n++){V=prod(V,D);power.push(V.reduce((a,v,i)=>add(a,mul(v,tr[i])),Z));
   let z=Z;for(let j=1;j<=n;j++){const q=mul(sums[n-j],power[j-1]);z=j%2?add(z,q):sub(z,q);}sums[n]=div(z,F(n));}
  const p=[sums[4],sub(Z,sums[3]),sums[2],sub(Z,sums[1]),O];
  let check=scalar(Z);for(const q of p.slice().reverse())check=addv(prod(check,D),scalar(q));if(!check.every(zero))throw Error('Cayley-Hamilton failure');
  out.push({sites:[x,y],coefficients:p});
 }
 return out;
}
module.exports={pairHues};
