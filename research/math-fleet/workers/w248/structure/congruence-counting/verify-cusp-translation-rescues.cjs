'use strict';
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {singleTransfer}=require('./physical-single-cusp-transfer.cjs');
const {adjacentTransfer}=require('./physical-adjacent-cusp-transfer.cjs');
const canonical=A=>A.find(x=>x)<0?A.map(x=>-x):A;
const multiply=([a,b,c,d],[e,f,g,h])=>canonical([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
const inverse=([a,b,c,d])=>[d,-b,-c,a];
const I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[I,S,T,V];
function rescue(v,wc,includeTransfer=false){
 const {s,j,q,n,cap,parts}=v;if(j+s/2>n)return {...v,capacityOnly:true};
 const shapes=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned,records=[],unpaid=[];
 const R=Math.floor((cap-(s===2?6:4))/3),rest=parts.slice();rest.splice(rest.indexOf(q),1);rest.splice(rest.indexOf(q),1);
 const fixedDiameter=2*Math.max(0,...rest);
 for(const [index,shape] of shapes.entries()){
  const U=[...new Map(shape.flatMap(x=>marks.map(m=>{const u=multiply(x,m);return [u.join(),u];}))).values()];
  const diam=Math.max(...U.flatMap(x=>U.map(y=>wc(multiply(inverse(x),y)).projectiveHeight)));
  const z=(s===2?singleTransfer:adjacentTransfer)(shape,j,cap,true),cases=[];
  for(const sample of z.samples||[]){
   const {u,A,score,e,delta}=sample,B=A.map(x=>multiply(inverse(u),x)),both=new Set(B.flatMap(x=>marks.map(m=>multiply(x,m).join())));
   const selected=[I];const outward=[1,e,0,1];both.add(S.join());both.add(outward.join());
   if(s===2&&delta===1)both.add(I.join());
   if(s===4){selected.push(outward);both.add(multiply(outward,S).join());both.add(multiply(outward,[1,e,0,1]).join());}
   const any=new Set([...B,...selected].flatMap(x=>marks.map(m=>multiply(x,m).join())));
   if(score!==both.size+any.size)throw Error('signed incidence at source');
   const marksByKey=new Map();for(const [i,b] of B.entries())for(const sign of [-1,1]){
    const y=multiply([1,sign,0,1],b),key=y.join();if(both.has(key)||marksByKey.has(key))continue;
    const d=wc(y).projectiveHeight;
    if(d+diam>=34||rest.length&&2*d+fixedDiameter>=53||d+R+1>=50)continue;
    marksByKey.set(key,{i,sign,y,d,gain:any.has(key)?1:2});
   }
   const all=[...marksByKey.values()].sort((a,b)=>a.d-b.d||a.i-b.i||a.sign-b.sign);
   let next=score;const used=[];for(const t of all){if(next>cap)break;next+=t.gain;used.push(t);}
   if(next<=cap)unpaid.push({index,sample,normalized:B,score,protected:all});
   cases.push({score,next,witnesses:used});
  }
  const {samples: _samples,...transfer}=z;
  records.push({index,diameter:diam,exposed:z.exposed,...(includeTransfer?{transfer}:{}),cases});
 }return {...v,R,fixedDiameter,records,unpaid};
}
module.exports={rescue};