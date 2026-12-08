'use strict';
function pentagonAxisSupports(K,kernel,hue){
 const {Z,C,add,sub,scale,mul,times,minus,plus}=K,{d,w,base}=kernel,T=[C(2),K.X[1],K.X[2]],ans=[];
 const form=(a,b=[])=>[a,b],minusF=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],old=base.map(v=>form(v));
 for(let axis=0;axis<5;axis++)for(let j=0;j<3;j++)for(let h=0;h<6;h++){
 const L=base[h],A=T[j],dot=add(scale(w[0],K.X[axis]),scale(w[1],times(K.k,K.Y[axis]))),sp=T.map(B=>form(L,scale(d,times(C(4),minus(A,B))))),normW=add(scale(d,minus(K.K[hue][0],C(4))),scale(w[0],C(4))),seed=form(add(L,sub(normW,scale(d,C(4)))),sub(scale(d,times(C(4),A)),scale(dot,C(2))));
 const pinBranch=!sub(L,scale(d,times(C(4),minus(C(2),A)))).length,alt=minus(A,C(1)),raw=[];
 function test(z){const [a,b]=z;const f=pinBranch?add(a,scale(b,alt)):add(add(scale(mul(d,mul(a,a)),C(4)),scale(mul(d,mul(a,b)),times(C(4),A))),mul(sub(scale(d,C(4)),L),mul(b,b)));if(!f.length)throw Error('unexpected generic nonpin axial observer '+[axis,j,h]);raw.push(K.norm(f));}
 for(let i=0;i<3;i++)if(i!==j)for(const v of old)test(minusF(sp[i],v));
 for(const v of [...old,...sp,form([])])test(minusF(seed,v));
 ans.push({id:[axis,j,h],pinBranch,raw});
 }return ans;
}
module.exports={pentagonAxisSupports};
