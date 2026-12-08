'use strict';
function realQuadraticExtension(B,D,A) {
 const add=(a,b)=>a.map((v,i)=>B.add(v,b[i])),sub=(a,b)=>a.map((v,i)=>B.sub(v,b[i])),mul=(a,b)=>[B.add(B.mul(a[0],b[0]),B.mul(D,B.mul(a[1],b[1]))),B.add(B.mul(a[0],b[1]),B.mul(a[1],b[0]))],lift=a=>[a,B.O];
 const sd=B.sign(D);if(sd<0)throw Error('negative real field extension');const root=A.sqrt(B.at(D));
 function sign(a){const x=B.sign(a[0]),y=B.sign(a[1])*Number(sd!==0);if(!x)return y;if(!y||x===y)return x;return x*B.sign(B.sub(B.mul(a[0],a[0]),B.mul(D,B.mul(a[1],a[1]))));}
 return {O:lift(B.O),I:lift(B.I),C:n=>lift(B.C(n)),add,sub,mul,at:v=>A.add(B.at(v[0]),A.mul(B.at(v[1]),root)),sign,lift};
}
function groundOfLowBank(B){return {...B.K,sign:B.sgn,at:B.at,lift:x=>x};}
function bankSeedModel(B,q,extend) {
 const G=groundOfLowBank(B),E=extend(G,q.d,B.A),lift=E.lift,den=lift(q.den),W=q.a.map((a,i)=>[a,q.b[i]]);
 return {E,lift,den,W};
}
function seedLowPositions(B,seed) {
 const {E,lift,den,W}=seed,{O,I,C,add,sub,mul,sign,at}=E,{A}=B,K=B.K,k=lift(K.k),sq=a=>mul(a,a),h=sq(den),old=B.old.map(z=>mul(lift(z),h)),norm=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),fresh=[];
 for(const p of K.pins){const v=p.map((a,i)=>sub(W[i],mul(lift(a),den))),hue=norm(v,v);if(!sign(hue))return {lower:true};
  if(!old.concat(fresh).some(h=>!sign(sub(hue,h))))fresh.push(hue);}
 if(fresh.length!==3)return {lower:true};
 if(!sign(sub(norm(W,W),mul(C(4),h))))return {sixth:true};
 function innerSign(a,b,d){const x=sign(a),y=sign(b)*Number(sign(d)!==0);if(!x)return y;if(!y||x===y)return x;return x*sign(sub(sq(a),mul(sq(b),d)));}
 function equality(A0,A1,D,B1,F){return innerSign(A0,A1,D)===sign(B1)*Number(sign(F)!==0)&&!innerSign(sub(add(sq(A0),mul(sq(A1),D)),mul(sq(B1),F)),mul(C(2),mul(A0,A1)),D);}
 const bank=[];
 function insert(a,b,d,den,iv=null){if(sign(d)<0)return;
  if(!iv){const dr=A.sqrt(at(d));iv=a.map((z,i)=>A.div(A.add(at(z),A.mul(at(b[i]),dr)),at(den)));}
  for(const s of bank)if(s.iv.every((z,i)=>A.overlap(z,iv[i]))&&[0,1].every(i=>equality(sub(mul(a[i],s.den),mul(s.a[i],den)),mul(b[i],s.den),d,mul(s.b[i],den),s.d)))return;
  bank.push({a,b,d,den,iv});
 }
 K.pins.forEach(p=>insert(p.map(lift),[O,O],O,I));insert(W,[O,O],O,den);if(bank.length!==6)throw Error('non-distinct low seed');
 for(const s of B.sites.slice(5))insert(s.a.map(lift),s.b.map(lift),lift(s.d),lift(s.den),s.iv);
 for(const ax of B.axes.filter(a=>a.bs.length===3)){const N=lift(ax.N),axis=ax.v.map(lift);
  for(const hv of fresh)for(const orig of ax.bs){const b=mul(lift(orig),h),nh=mul(N,h),d=add(sq(b),mul(nh,sub(hv,mul(C(4),h)))),q=axis.map(v=>mul(v,b));
   insert(q,axis,d,nh);insert(q,axis.map(v=>sub(O,v)),d,nh);
  }
 }
 return {points:bank.map(q=>q.iv)};
}
module.exports={realQuadraticExtension,groundOfLowBank,bankSeedModel,seedLowPositions};
