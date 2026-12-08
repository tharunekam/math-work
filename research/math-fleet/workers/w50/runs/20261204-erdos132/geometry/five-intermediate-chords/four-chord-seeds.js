'use strict';
function intermediateCharts(model,K,P) {
 const {O,I,C,k,X,Y,add,sub,mul,zero}=K,{trim,scale,plus,minus,times}=P,n=model.h,idx=model.P.map(t=>t[0]),ix=new Set(idx),mods=x=>(x%n+n)%n,syms=[];
 for(const sg of [-1,1])for(let t=0;t<n;t++)if(idx.every(i=>ix.has(mods(sg*i+t))))syms.push([sg,t]);
 const charts=[],dot=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),dist=(p,q)=>{const v=p.map((x,j)=>sub(x,q[j]));return dot(v,v);};
 function put(name,Q,axis){const L=K.old.map(a=>scale(Q[0],a));for(const [x,y] of K.pins){const sp=minus(plus(scale(Q[0],C(4)),Q[3]),scale(plus(scale(Q[1],x),scale(Q[2],mul(k,y))),C(2)));if(!L.some(v=>!minus(v,sp).length))L.push(sp);}
  if(L.length<7||L.length>8)throw Error('bad four-chord seed cover');
  if(minus(plus(times(Q[1],Q[1]),scale(times(Q[2],Q[2]),k)),times(Q[0],Q[3])).length)throw Error('seed norm');
  charts.push({name,Q,L,axis,ban:[Q[0],...L,...L.flatMap((a,i)=>L.slice(0,i).map(b=>minus(a,b)))]});
 }
 for(const i of idx){if(i!==Math.min(...syms.map(([sg,t])=>mods(sg*i+t))))continue;
  for(const [h,color] of K.old.entries()){const j=X.findIndex((x,j)=>zero(sub(dist([x,Y[j]],[X[i],Y[i]]),color)));if(j<0)throw Error('no old circle frame');
   const D=[I,O,k],rs=[mul(C(-2),sub(X[j],X[i])),mul(C(-2),mul(k,sub(Y[j],Y[i])))],x=plus(scale(D,X[j]),rs),y=plus(scale(D,Y[j]),[O,...rs]),t=plus(scale(plus(scale(x,X[i]),scale(y,mul(k,Y[i]))),C(2)),scale(D,sub(color,C(4))));
   put('pin-'+i+'-h'+h,[D,x,y,t],false);
  }
 }
 const used=new Set();for(let i=0;i<5;i++)for(let j=0;j<i;j++){const axis=mods(idx[i]+idx[j]);if(axis!==Math.min(...syms.map(([sg,t])=>mods(sg*axis+2*t)))||used.has(axis))continue;used.add(axis);
  const dx=sub(K.pins[i][0],K.pins[j][0]),dy=sub(K.pins[i][1],K.pins[j][1]),v=[mul(k,dy),sub(O,dx)];put('axis-'+axis,[[I],trim([O,v[0]]),trim([O,v[1]]),[O,O,dot(v,v)]],true);
 }
 return charts;
}
function intermediateResidue(order,indices,p) {
 if((p-1)%order)throw Error('host does not split');const mod=x=>(x%p+p)%p;
 function pow(a,n){let b=1;while(n){if(n%2)b=mod(a*b);a=mod(a*a);n=Math.floor(n/2);}return b;}
 const z=Array.from({length:p-2},(_,i)=>i+2).find(v=>pow(v,order)===1&&Array.from({length:order-1},(_,i)=>i+1).every(j=>pow(v,j)!==1)),u=mod(z+pow(z,p-2)),k=mod(4-u*u),X=[2,u],Y=[0,1];
 for(let i=2;i<order;i++){X.push(mod(u*X[i-1]-X[i-2]));Y.push(mod(u*Y[i-1]-Y[i-2]));}
 return {prime:p,u,k,mod,pins:indices.map(i=>[X[i],Y[i]]),det:(a,b)=>mod(a[0]*b[1]-a[1]*b[0])};
}
module.exports={intermediateCharts,intermediateResidue};
