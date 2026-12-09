'use strict';
const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const Z=integerPolynomials(),{add,sub,mul,gcd,prim,without}=Z;
const K=n=>n===0?[]:[BigInt(n)],T=[0n,1n],O=K(1);
const sk=(p,n)=>p.map(x=>x*BigInt(n)),neg=p=>sk(p,-1);
function exact(a,b){let r=a.slice(),q=[];if(!b.length)throw Error('zero denominator');
 while(r.length>=b.length){const k=r.length-b.length,z=r.at(-1);if(z%b.at(-1))throw Error('nonintegral quotient');
 const u=z/b.at(-1);q[k]=u;const s=Array(k).fill(0n).concat(sk(b,u));r=sub(r,s);}
 if(r.length)throw Error('remainder');return Array.from({length:q.length},(_,i)=>q[i]||0n);
}
const ig=(a,b)=>b?ig(b,a%b):a<0n?-a:a;
function extension(delta){
 function E(p,q=[],r=O){if(!p.length&&!q.length)return [[],[],O];if(!r.length)throw Error('zero denominator');
 let v=gcd(gcd(p,q),r);if(v.length>1){p=exact(p,v);q=exact(q,v);r=exact(r,v);}
 let d=[...p,...q,...r].reduce(ig,0n);if(r.at(-1)<0n)d=-d;if(d!==1n){p=p.map(x=>x/d);q=q.map(x=>x/d);r=r.map(x=>x/d);}return [p,q,r];
 }
 const c=n=>E(K(n)),plus=(a,b)=>E(add(mul(a[0],b[2]),mul(b[0],a[2])),add(mul(a[1],b[2]),mul(b[1],a[2])),mul(a[2],b[2]));
 const times=(a,b)=>E(add(mul(a[0],b[0]),mul(delta,mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0])),mul(a[2],b[2]));
 const minus=(a,b)=>plus(a,[neg(b[0]),neg(b[1]),b[2]]),sq=a=>times(a,a);
 const norm=a=>sub(mul(a[0],a[0]),mul(delta,mul(a[1],a[1])));
 const divide=(a,b)=>times(a,E(mul(b[0],b[2]),neg(mul(b[1],b[2])),norm(b)));
 const scale=(a,k)=>E(sk(a[0],k),sk(a[1],k),a[2]);
 return {E,c,plus,minus,times,sq,norm,divide,scale};
}
function model(kind){
 let delta;
 const t=T,tt=mul(t,t),one=O,four=K(4);
 if(kind===1){const a=sub(add(tt,t),one);delta=mul(sub(four,mul(a,a)),sub(four,mul(add(a,t),add(a,t))));}
 if(kind===2){delta=mul(sub(four,tt),sub(add(sk(tt,3),sk(t,2)),one));}
 if(kind===3){const e=sub(one,t);delta=sub(mul(tt,mul(e,e)),sk(mul(e,sub(add(sk(tt,2),sk(t,2)),K(3))),4));}
 const R=extension(delta),{E,c,plus,minus,times,sq,divide,scale}=R,W=E([],O),z=E(T);
 let a,b,XY,XZ,YZ;
 if(kind===1){b=z;a=minus(plus(sq(b),b),c(1));}
 if(kind===2){a=z;const A=minus(c(4),sq(a)),V=minus(plus(scale(sq(a),3),scale(a,2)),c(1));
  b=divide(plus(minus(minus(scale(W,2),A),V),c(3)),scale(a,4));}
 if(kind===3){b=z;const d=minus(c(1),b);a=divide(minus(W,times(b,d)),scale(d,2));}
 const A=minus(c(4),sq(a)),B=minus(c(4),sq(plus(a,b))),D=minus(c(4),sq(plus(c(1),b)));
 const V=minus(scale(sq(a),4),sq(minus(c(1),a))),U=minus(minus(c(4),scale(b,4)),sq(b));
 if(kind===1){XY=W;YZ=divide(minus(plus(plus(B,D),sq(minus(c(1),a))),minus(c(4),scale(b,4))),c(2));XZ=divide(times(XY,YZ),B);}
 if(kind===2){YZ=divide(minus(plus(B,D),V),c(2));XY=divide(times(W,plus(V,times(minus(c(1),a),plus(plus(c(1),a),scale(b,2))))),scale(V,2));XZ=minus(XY,W);}
 if(kind===3){const XU=plus(minus(c(2),scale(b,2)),times(a,b));XY=minus(A,XU);
  XZ=divide(minus(minus(plus(B,sq(plus(c(1),a))),c(1)),U),c(2));YZ=divide(times(XY,XZ),A);}
 const HX=plus(minus(minus(plus(plus(A,B),D),scale(XY,2)),scale(YZ,2)),scale(XZ,2));
 const L={'01':plus(minus(plus(A,B),scale(XY,2)),sq(b)),'02':plus(HX,c(1)),'03':c(4),
  '12':minus(c(4),scale(b,4)),'13':minus(c(4),scale(times(a,b),4)),'16':scale(sq(b),4),
  '23':plus(minus(plus(B,D),scale(YZ,2)),sq(minus(c(1),a))),'24':plus(minus(plus(B,D),scale(YZ,2)),sq(plus(c(1),a))),'34':scale(sq(a),4)};
 const forbidden=[z,minus(z,c(1)),a,minus(a,c(1)),b,minus(b,c(1))].map(R.norm).filter(q=>q.length);
 return {R,L,HX,forbidden};
}
const ids=Array.from({length:7},()=>[]);let e=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)ids[i][j]=e++;
function kindFor(w){const d=(a,b)=>w[ids[a][b]];
 if(d(1,2)===d(2,3)&&d(1,6)===d(2,4))return 1;
 if(d(2,3)===d(3,4)&&d(0,2)===d(1,3))return 2;
 if(d(0,1)===d(1,2)&&d(0,2)===d(2,4))return 3;
 if(d(0,2)===d(1,6)&&d(1,6)===d(3,4))return 4;
 return 0;}
function eliminates(p,l,r,den){
 if(!p.length)return false;const n=p.length-1,L=[BigInt(l),BigInt(r)],D=[BigInt(den),BigInt(den)];
 let out=[],h=O;for(let i=n;i>=0;i--){out=add(mul(out,L),sk(h,p[i]));h=mul(h,D);}
 return out.length===n+1&&out[0]!==0n&&(out.every(x=>x>=0n)||out.every(x=>x<=0n));
}
const cache=new Map();
function projection(w){const k=kindFor(w);if(!k||k===4)return null;if(cache.has(w))return cache.get(w);
 const {R,L,HX,forbidden}=model(k),{plus,minus,times,scale,sq}=R,labels=[];
 for(const [key,value]of Object.entries(L)){const i=Number(key[0]),j=Number(key[1]);labels[Number(w[ids[i][j]])-1]=value;}
 if(labels.filter(Boolean).length!==7)throw Error('unmapped distance rank');
 const q=new Map();
 function polynomial(i,j,h){const tag=i*64+j*8+h;if(q.has(tag))return q.get(tag);
 const [a,b,c]=[labels[i],labels[j],labels[h]],num=plus(minus(minus(scale(a,2),b),c),scale(L['02'],2));
 const eq=minus(plus(sq(num),times(HX,sq(minus(c,b)))),scale(times(HX,a),16));
 let p=prim(R.norm(eq));if(p.length)for(const f of forbidden)if(f.length>1)p=without(p,f);q.set(tag,p);return p;
 }
 const v={index:k===2?0:1,polynomial};cache.set(w,v);return v;
}
module.exports={kindFor,projection,eliminates,model};
