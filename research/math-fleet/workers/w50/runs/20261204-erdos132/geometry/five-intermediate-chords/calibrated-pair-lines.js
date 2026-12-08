'use strict';

// Integer univariate coefficient arrays, in ascending powers of the circle phase.
const {diffZ:sub,prodZ:mul,gcdZ:gcd,primitiveZ,divZ,nztrim}=require('../six-higher-model-nine-projection.js');
const scale=(a,z)=>nztrim(a.map(x=>x*BigInt(z))),add=(a,b)=>sub(a,scale(b,-1)),sq=a=>mul(a,a);
const equal=(a,b)=>!sub(a,b).length, pairs=(n)=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,j+i+1])).flat();
function angular(model){
 const I=[1n],O=[],u=[0n,1n],w=sq(u),k=model==='ap'?1:3;
 const b=add(I,scale(w,k)),c=sub(I,scale(w,k)),s=scale(u,2);
 let D,pins;
 if(model==='ap'){
   D=sq(b);const C=sub(sq(c),sq(s)),S=scale(mul(c,s),2);
   pins=[[D,O],[mul(b,c),mul(b,s)],[mul(b,c),scale(mul(b,s),-1)],[C,S],[C,scale(S,-1)]];
 }else if(model==='triangle'){
   D=scale(b,2);pins=[[D,O],[scale(b,-1),scale(b,-1)],[scale(b,-1),b],
     [scale(c,2),scale(s,2)],[sub(scale(c,-1),scale(s,3)),sub(c,s)]];
 }else throw Error('unknown model');
 const norm=(x,y)=>add(sq(x),scale(sq(y),k)),old=[];
 for(const [i,j] of pairs(5)){const h=norm(sub(pins[i][0],pins[j][0]),sub(pins[i][1],pins[j][1]));if(!old.some(a=>equal(a,h)))old.push(h);}
 if(old.length!==4)throw Error('expected four old hues');
 return {pins,D,norm,old,k};
}
function bank(model){
 const {pins,D,norm,old,k}=angular(model),ids=[0,1,2,3,4],templates=[];
 function make(i,h,j,l,rhs,fresh,tag){
   const lx=scale(sub(pins[l][0],pins[j][0]),2),ly=scale(sub(pins[l][1],pins[j][1]),2*k),L=add(sq(lx),sq(ly));
   const X=[mul(rhs,lx),scale(ly,-1)],Y=[mul(rhs,ly),lx];
   const a=sub(X[0],mul(L,pins[i][0])),b=sub(Y[0],mul(L,pins[i][1]));
   const Q=[sub(norm(a,b),mul(old[h],sq(L))),scale(add(mul(a,X[1]),scale(mul(b,Y[1]),k)),2),norm(X[1],Y[1])];
   const hues=fresh.map(t=>{const dx=scale(sub(pins[i][0],pins[t][0]),2),dy=scale(sub(pins[i][1],pins[t][1]),2*k);
     return [add(mul(old[h],L),add(mul(dx,X[0]),mul(dy,Y[0]))),add(mul(dx,X[1]),mul(dy,Y[1]))];});
   templates.push({tag,L,X,Y,Q,hues});
 }
 for(const [i,j] of pairs(5))for(let h=0;h<4;h++)for(let b=0;b<4;b++)make(i,h,i,j,sub(old[h],old[b]),ids.filter(t=>t!==i&&t!==j),['two',i,h,j,b]);
 for(const i of ids)for(let h=0;h<4;h++)for(const [j,l] of pairs(5)){if(i!==j&&i!==l)make(i,h,j,l,[],ids.filter(t=>t!==i&&t!==l),['axis',i,h,j,l]);}
 return {templates,old,D};
}
const det=(a,b,c,d)=>sub(mul(a,d),mul(b,c));
function pairProjection(S,T,match,old){
 const [[i,j],[l,m]]=match;
 function line(h,k){
   const [c,v]=S.hues[h],[C,V]=T.hues[k];
   return [mul(v,T.L),scale(mul(V,S.L),-1),sub(mul(C,S.L),mul(c,T.L))];
 }
 const [a,b,c]=line(i,l),[d,e,f]=line(j,m);
 const H=det(a,b,d,e),R=det(c,b,f,e),V=det(a,c,d,f);
 function norm(Q,x,h){return add(add(mul(Q[0],sq(h)),mul(Q[1],mul(x,h))),mul(Q[2],sq(x)));}
 if(S===T&&i===l&&j===m)return {poly:[1n],kind:'same site'};
 if(H.length){
   const n=norm(S.Q,R,H),m=norm(T.Q,V,H);
   if(n.length||m.length)return {poly:gcd(n,m),kind:'two lines'};
   const comp=(C,r)=>add(mul(C[0],H),mul(C[1],r));
   if(equal(mul(comp(S.X,R),T.L),mul(comp(T.X,V),S.L))&&equal(mul(comp(S.Y,R),T.L),mul(comp(T.Y,V),S.L)))return {poly:H,kind:'coincident generic points'};
   for(const [site,r] of [[S,R],[T,V]]){
     const hues=site.hues.map(z=>comp(z,r)),den=mul(site.L,H);
     if(hues.some(h=>old.some(o=>equal(h,mul(o,den))))||pairs(3).some(([a,b])=>equal(hues[a],hues[b])))return {poly:H,kind:'degenerate generic palette'};
   }
   return {poly:null,kind:'generic rational pair'};
 }
 if(R.length||V.length)return {poly:gcd(R,V),kind:'inconsistent generic lines'};
 let [A,B,C]=b.length?[a,b,c]:[d,e,f];
 if(!B.length)throw Error('two fresh projections constant on one seed');
 if(S===T&&(i===l||j===m)){
   const sameIndex=i===l?i:j;
   const slope=S.hues[sameIndex][1];
   if(slope.length)return {poly:slope,kind:'equal spoke on same template'};
 }
 const [q0,q1,q2]=S.Q,[t0,t1,t2]=T.Q;
 const U=mul(t2,sq(A)),W=sub(scale(mul(t1,mul(A,B)),-1),scale(mul(t2,mul(A,C)),2)),Z=add(add(mul(t0,sq(B)),mul(t1,mul(C,B))),mul(t2,sq(C)));
 const res=sub(sq(det(q2,q0,U,Z)),mul(det(q2,q1,U,W),det(q1,q0,W,Z)));
 return {poly:res.length?res:null,kind:res.length?'quadratic resultant':'generic quadratic pair'};
}
function eliminateAngular(q,forbidden){
 if(!q)return null;
 q=primitiveZ(q);
 const der=q.slice(1).map((a,i)=>BigInt(i+1)*a);
 q=divZ(q,gcd(q,der));
 return primitiveZ(divZ(q,gcd(q,forbidden)));
}
function angleGuard(old,D){
 let q=D;
 for(const a of old)q=mul(q,a);
 for(const [i,j] of pairs(old.length))q=mul(q,sub(old[i],old[j]));
 return eliminateAngular(q,[1n]);
}
function matches(){
 return pairs(3).flatMap(p=>[0,1,2].flatMap(i=>[0,1,2].filter(j=>j!==i).map(j=>[p,[i,j]])));
}
function pairLedger(model,seed,first=0,end=280) {
 const B=bank(model),S=B.templates[seed],guard=angleGuard(B.old,B.D),patterns=matches();
 const polys=new Map(),wild=[];
 let constant=0;
 for(let t=first;t<end;t++){
   const T=B.templates[t];
   for(const [j,m] of patterns.entries()){
     const x=pairProjection(S,T,m,B.old);
     const q=eliminateAngular(x.poly,guard);
     if(q===null){wild.push([t,j,x.kind]);continue;}
     if(q.length<=1){constant++;continue;}
     const key=q.join(',');
     if(!polys.has(key))polys.set(key,{p:q.map(String),pairs:[]});
     polys.get(key).pairs.push([t,j]);
   }
 }
 return {model,seed,tag:S.tag,first,end,patterns:patterns.length,constant,wild,polynomials:[...polys.values()]};
}
module.exports={angular,bank,pairProjection,eliminateAngular,angleGuard,matches,pairLedger};
if(require.main===module){
 const [model,seed,first,end]=process.argv.slice(2);
 console.log(JSON.stringify(pairLedger(model,Number(seed),Number(first||0),Number(end||280))));
}
