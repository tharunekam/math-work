'use strict';
// Match two spokes of an unknown axial signed radius to a symmetric pair of spokes
// of the high observer. Its normalized seed satisfies x=t*y on an explicit rational conic.
function pentagonSharedConics(K,F){
 const {C,Z,k,X,Y,mul,add,sub,scale,conj,times,plus,minus}=K,T=[C(2),X[1],X[2]],charts=[];
 for(const d of [1,2])for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){const c=3-a-b,Q=minus(T[b],T[a]),L=minus(Z,times(k,Y[d])),Q2=times(Q,Q),four=C(4),two=C(2);
  // lambda=L/Q. Clear Q^2 in the conic and keep scaled common denominator Q*D.
  const D=[minus(times(Q2,k),times(four,times(L,L))),Z,Q2],N=[minus(times(two,times(Q2,times(k,Y[d]))),times(four,times(Q,times(T[a],L)))),times(two,times(Q2,X[d]))],den=scale(D,Q);
  const yn=scale(N,Q),xn=[Z,...yn],rn=scale(N,L),den2=mul(den,den),w=[xn,yn],old=K.K.slice(0,2).map(h=>scale(den2,h[0]));
  const pin=j=>[scale(den,X[j]),scale(den,Y[j])],ax=j=>[scale(rn,X[j]),scale(rn,Y[j])],sp=Array.from({length:5},(_,j)=>K.distance(w,pin(j))),free=T.map(t=>scale(sub(add(den2,mul(rn,rn)),scale(mul(den,rn),t)),four));
  if(sub(free[a],sp[d]).length||sub(free[b],sp[5-d]).length)throw Error('wrong conic signs');
  const base=[...old,...sp],next=free[c],full=[...base,next],tests=[];
  for(let j=0;j<5;j++)tests.push({kind:'third',j,eq:sub(next,sp[j])});
  for(let axis=0;axis<5;axis++){const h=K.distance(w,ax(axis));for(let j=0;j<8;j++)tests.push({kind:'seed-edge',axis,j,eq:sub(h,full[j])});}
  const linearRoot=minus(Z,N[0]),linDen=N[1],res=plus(times(Q2,times(linearRoot,linearRoot)),times(D[0],times(linDen,linDen)));
  charts.push({d,a,b,c,Q,L,D,N,den,den2,w,rn,base,next,full,tests,line:!res.some(Boolean),lineTop:linearRoot,lineBottom:linDen});
 }return charts;
}
module.exports={pentagonSharedConics};
