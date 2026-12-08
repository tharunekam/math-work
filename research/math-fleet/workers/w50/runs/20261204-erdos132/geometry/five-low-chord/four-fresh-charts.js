'use strict';
function fourFreshCharts(order,gap,K,P) {
 const {O,I,C,k,add,sub,mul,zero}=K,{plus,minus,scale,times,trim}=P;
 const u=order===6?I:[0n,1n,0n],X=[C(2),u],Y=[O,I];
 for(let j=2;j<order;j++){X.push(sub(mul(u,X[j-1]),X[j-2]));Y.push(sub(mul(u,Y[j-1]),Y[j-2]));}
 const indices=Array.from({length:order},(_,i)=>i).filter(i=>i!==0&&(order===6||i!==gap));
 const charts=[],spokes=(Q)=>K.pins.map(([x,y])=>minus(plus(scale(Q[0],C(4)),Q[3]),scale(plus(scale(Q[1],x),scale(Q[2],mul(k,y))),C(2))));
 function register(name,Q,axis,match) {
  const old=K.labels.slice(0,3).map(a=>scale(Q[0],a[0])),sp=spokes(Q),L=old.slice();
  for(const v of sp)if(!L.some(x=>!minus(x,v).length))L.push(v);
  if(L.length!==7){if(axis)return;throw Error('unexpected pencil palette');}
  if(match&&!minus(sp[match.i],old[match.h]).every(zero))throw Error('incorrect old spoke');
  charts.push({name,Q,L,axis,ban:[Q[0],...L,...L.flatMap((a,i)=>L.slice(0,i).map(b=>minus(a,b)))]});
 }
 for(let a=0;a<indices.length;a++){
  const i=indices[a],mirror=(order+(order===6?0:gap)-i)%order;if(i>mirror)continue;
  for(let h=1;h<=3;h++){const j=(i+h)%order,D=[I,O,k],rad=[mul(C(-2),sub(X[j],X[i])),mul(C(-2),mul(k,sub(Y[j],Y[i])))];
   const x=plus(scale(D,X[j]),rad),y=plus(scale(D,Y[j]),[O,...rad]);
   const t=plus(scale(plus(scale(x,X[i]),scale(y,mul(k,Y[i]))),C(2)),scale(D,sub(K.labels[h-1][0],C(4))));
   register('old-'+i+'-'+h,[D,x,y,t],false,{i:a,h:h-1});
  }
 }
 const axes=[];
 for(let a=0;a<5;a++)for(let b=0;b<a;b++){const dx=sub(K.pins[a][0],K.pins[b][0]),dy=sub(K.pins[a][1],K.pins[b][1]),v=[mul(k,dy),sub(O,dx)];
  if(axes.some(w=>zero(sub(mul(v[0],w[1]),mul(v[1],w[0])))))continue;axes.push(v);
  register('axis-'+b+'-'+a,[[I],trim([O,v[0]]),trim([O,v[1]]),trim([O,O,add(mul(v[0],v[0]),mul(k,mul(v[1],v[1])))])],true,null);
 }
 for(const {Q} of charts)if(minus(plus(times(Q[1],Q[1]),scale(times(Q[2],Q[2]),k)),times(Q[0],Q[3])).length)throw Error('invalid seed chart');
 return charts;
}
module.exports={fourFreshCharts};
