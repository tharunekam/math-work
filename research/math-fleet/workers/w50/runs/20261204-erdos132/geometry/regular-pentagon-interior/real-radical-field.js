'use strict';
function pentagonRealField(f,K,F,boxes,root){
 const I=boxes(f,F,128),t=I.boxes[root],field=I.field(t),g=I.div(I.sub(I.sqrt(I.c(5)),I.c(1)),I.c(2)),zero=[],one=[K.C(1)];
 if(f.at(-1)!==1n)throw Error('monic parameter polynomial required');
 function reduce(p){p=p.slice();for(let i=p.length-1;i>=f.length-1;i--){const q=p[i];for(let j=0;j<f.length-1;j++)p[i-(f.length-1)+j]=K.minus(p[i-(f.length-1)+j],K.times(q,K.C(f[j])));}
  p.length=Math.min(p.length,f.length-1);while(p.length&&!p.at(-1).some(Boolean))p.pop();return p;}
 const add=(a,b)=>reduce(K.add(a,b)),sub=(a,b)=>reduce(K.sub(a,b)),mul=(a,b)=>reduce(K.mul(a,b)),C=n=>reduce([K.C(n)]),neg=a=>sub(zero,a),sq=a=>mul(a,a),trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;},at=p=>{let z=I.c(0);for(let i=p.length-1;i>=0;i--)z=I.add(I.mul(z,t),I.add(I.c(p[i][0]),I.mul(I.c(p[i][1]),g)));return z;};
 const signs=new Map();function sign(p){const h=p.map(q=>q.join(',')).join(':');if(signs.has(h))return signs.get(h);const iv=at(p);let s=iv[0]>0n?1:iv[1]<0n?-1:0;if(!s&&p.length){
    const A=trim(p.map(q=>2n*q[0]-q[1])),B=trim(p.map(q=>q[1])),a=field.sign(A),b=field.sign(B);if(!a)s=b;else if(!b||a===b)s=a;else s=a*field.sign(K.norm(p));}
  signs.set(h,s);return s;}
 function radicalSign(a,b,d){const x=sign(a),y=sign(b)*Number(sign(d)!==0);if(!x)return y;if(!y||x===y)return x;return x*sign(sub(sq(a),mul(sq(b),d)));}
 function equalRadical(a,b,d,c,e){const lhs=radicalSign(a,b,d),rhs=-sign(c)*Number(sign(e)!==0);if(lhs!==rhs)return false;if(!lhs)return true;return radicalSign(sub(add(sq(a),mul(sq(b),d)),mul(sq(c),e)),mul(C(2),mul(a,b)),d)===0;}
 function same(x,y){for(let i=0;i<2;i++){const a=sub(mul(x.o[i],y.den),mul(y.o[i],x.den)),b=mul(x.dir[i],y.den),c=neg(mul(y.dir[i],x.den));if(!equalRadical(a,b,x.rad,c,y.rad))return false;}return true;}
 function enclose(x){const rad=I.sqrt(at(x.rad)),den=at(x.den);return x.o.map((v,i)=>I.div(I.add(at(v),I.mul(at(x.dir[i]),rad)),den));}
 return {I,at,sign,add,sub,mul,neg,sq,C,reduce,same,enclose,zero,one};
}
module.exports={pentagonRealField};
