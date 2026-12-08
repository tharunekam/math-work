'use strict';
function lowChordBank(order,gap,K,integerPolynomials,realBoxes) {
 const {O,I:one,C,k,add,sub,mul,zero}=K,F=integerPolynomials(),ival=realBoxes(K.minimal||(order===6?[-1n,1n]:[-1n,-2n,1n,1n]),F,144),embed=ival.field(ival.boxes.at(-1)),at=a=>embed.at(a),sgn=a=>zero(a)?0:embed.sign(a),two=C(2),four=C(4),sq=a=>mul(a,a),neg=a=>sub(O,a);
 const radius=K.radiusSq||four;
 const A=ival,ivk=at(k),old=K.old||K.labels.slice(0,3).map(v=>v[0]),pins=K.pins,axes=[],sites=[];
 const dot=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),minus=(p,q)=>p.map((a,i)=>sub(a,q[i]));
 function radicalSign(a,b,d){const x=sgn(a),y=sgn(b)*Number(sgn(d)!==0);if(!x)return y;if(!y||x===y)return x;return x*sgn(sub(sq(a),mul(sq(b),d)));}
 function eqRad(a,b,d,c,e){const left=radicalSign(a,b,d),right=sgn(c)*Number(sgn(e)!==0);return left===right&&!radicalSign(sub(add(sq(a),mul(sq(b),d)),mul(sq(c),e)),mul(two,mul(a,b)),d);}
 function same(q,r){return [0,1].every(i=>eqRad(sub(mul(q.a[i],r.den),mul(r.a[i],q.den)),mul(q.b[i],r.den),q.d,mul(r.b[i],q.den),r.d));}
 function normQuad(u,v,d){return [add(dot(u,u),mul(d,dot(v,v))),mul(two,dot(u,v))];}
 const oldSq=(q,i)=>normQuad(q.a.map((x,j)=>sub(x,mul(q.den,pins[i][j]))),q.b,q.d);
 function create(a,b,d,den){if(sgn(d)<0)return;const root=A.sqrt(at(d)),q={a,b,d,den,iv:a.map((v,i)=>A.div(A.add(at(v),A.mul(at(b[i]),root)),at(den)))};
  const oldD=old.map(v=>[mul(v,sq(den)),O]),hs=oldD.slice();
  for(let i=0;i<5;i++){const z=oldSq(q,i);if(!hs.some(h=>!radicalSign(sub(z[0],h[0]),sub(z[1],h[1]),d)))hs.push(z);}
  const rad=normQuad(a,b,d);q.unit=!radicalSign(sub(rad[0],mul(radius,sq(den))),rad[1],d);q.fresh=hs.length-old.length;
  if(q.unit&&sites.length>=5)return;
  if(sites.some(r=>q.iv.every((v,i)=>A.overlap(v,r.iv[i]))&&same(q,r)))return;sites.push(q);
 }
 for(const p of pins)create(p,[O,O],O,one);
 create([O,O],[O,O],O,one);
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  const e=minus(pins[j],pins[i]),N=dot(e,e),vert=[neg(mul(k,e[1])),e[0]];
  if(!axes.some(q=>zero(sub(mul(q.v[0],vert[1]),mul(q.v[1],vert[0]))))){const bs=[];for(const p of pins){const b=dot(vert,p);if(!bs.some(c=>zero(sub(c,b))))bs.push(b);}axes.push({v:vert,N:dot(vert,vert),bs});}
  const den=mul(two,mul(k,N));for(const a of old)for(const b of old){const u=add(sub(a,b),N),disc=mul(k,sub(mul(four,mul(N,a)),sq(u))),base=pins[i].map((x,l)=>add(mul(den,x),mul(k,mul(u,e[l]))));for(const sign of [one,C(-1)])create(base,vert.map(x=>mul(sign,x)),disc,den);}
 }
 for(const a of axes)for(const b of a.bs)for(const value of old){const d=add(sq(b),mul(a.N,sub(value,radius)));for(const s of [one,C(-1)])create(a.v.map(v=>mul(v,b)),a.v.map(v=>mul(v,s)),d,a.N);}
 function dist(p,q){const e=p.map((v,i)=>A.sub(v,q[i]));return A.add(A.mul(e[0],e[0]),A.mul(ivk,A.mul(e[1],e[1])));}
 return {K,A,at,sgn,radicalSign,eqRad,same,sites,axes,old,oldSq,dist};
}
module.exports={lowChordBank};
