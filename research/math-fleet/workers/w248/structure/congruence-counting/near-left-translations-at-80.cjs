'use strict';
const {adjacentTransfer}=require('./fast-adjacent-split-transfer.cjs'),{enumerateCandidates}=require('./verify-terminal-through-32.cjs');
function verify(){
 const can=A=>A.find(v=>v)<0?A.map(v=>-v):A,mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]),inv=([a,b,c,d])=>[d,-b,-c,a];
 const I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[I,S,T,V],dist=new Map([[I.join(),0]]);
 let wave=[I];for(let d=1;d<=11;d++){const next=[];for(const x of wave)for(const g of marks.slice(1)){const y=mul(x,g),k=y.join();if(!dist.has(k)){dist.set(k,d);next.push(y);}}wave=next;}
 const shapes=enumerateCandidates(13,false,{closedMin:25,closedMax:25,slack:0,shapesOnly:true}).owned,diameters=[],rec=[];
 for(let i=0;i<shapes.length;i++){const U=[...new Map(shapes[i].flatMap(x=>marks.map(g=>{const y=mul(x,g);return[y.join(),y]}))).values()];
  const diameter=Math.max(...U.flatMap(x=>U.map(y=>dist.get(mul(inv(x),y).join())??99)));if(diameter!==11)throw Error('target diameter');diameters.push(diameter);
  const t=adjacentTransfer(shapes[i],6,29,true);for(const sample of t.samples||[]){const {u,v,e,A,score}=sample,E=A.map(x=>mul(inv(u),x)),both=new Set(E.flatMap(x=>marks.map(g=>mul(x,g).join())));
   const v0=mul(inv(u),v);if(v0.join()!==[1,e,0,1].join())throw Error('adjacent split normalization');both.add(S.join());both.add(mul(v0,S).join());both.add(v0.join());const witnesses=[];
   for(const [j,x]of E.entries())for(const sign of [-1,1]){const y=mul([1,sign,0,1],x),d=dist.get(y.join());
    if(!both.has(y.join())&&d<=6)witnesses.push({source:j,leftTranslation:sign,distance:d,y});}
   if(score!==29||!witnesses.length)throw Error('no external signed translation');
   rec.push({shape:i,u,e,v,paired:E,score,witness:witnesses[0]});
  }
 }
 if(rec.length!==20)throw Error('marked shape coverage');return {diameters,records:rec};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
