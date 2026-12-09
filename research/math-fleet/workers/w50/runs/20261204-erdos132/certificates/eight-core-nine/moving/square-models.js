'use strict';
const {add,sub,scale,mul,square,one,S}=require('./polynomial.js');
const origin=[];
const neg=p=>scale(p,-1);
const spin=([x,y])=>[neg(y),x];
const stages=t=>[t,spin(t),spin(spin(t)),spin(spin(spin(t)))];
const norm=(x,y)=>add(square(x),square(y));
function fromPairs(pins,pattern){
 const old=Array(Math.max(...pattern)+1);
 let k=0;for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++){
  const v=norm(sub(pins[i][0],pins[j][0]),sub(pins[i][1],pins[j][1])),c=pattern[k++];
  if(old[c]&&v.join(',')!==old[c].join(','))throw Error('pattern isometry');old[c]=v;
 }return old;
}
function rotations(pins){
 return [0,1,2,3].map(k=>pins.map(p=>pins.findIndex(q=>q.map(z=>z.join(',')).join('/')===stages(p)[k].map(z=>z.join(',')).join('/'))));
}
function model597(pattern){
 const D=add(one,square(S)),x=sub(add(one,scale(S,2)),square(S)),y=scale(mul(S,add(one,S)),2);
 const pins=[[neg(D),origin],[D,origin],[origin,neg(D)],[origin,D],[x,y],[neg(x),neg(y)],[neg(y),x],[y,neg(x)]];
 return {pins,old:fromPairs(pins,pattern),form:[1n,0n,1n],perms:rotations(pins),images:(x,y,h)=>stages([x,y]).map(([a,b])=>[a,b,h])};
}
function model1562(pattern){
 const D=add(one,square(S)),X=sub(one,square(S)),Y=scale(S,2);
 // Two unit squares. The reflection swapping them is not needed for the orbit reduction.
 const pins=[[D,origin],[X,Y],[neg(X),neg(Y)],[neg(Y),X],[Y,neg(X)],[neg(D),origin],[origin,D],[origin,neg(D)]];
 // The two group orientations can be labelled to agree with the input colors.
 for(const rev of [false,true]){if(rev)[pins[3],pins[4]]=[pins[4],pins[3]];
  for(const ax of [false,true]){if(ax)[pins[6],pins[7]]=[pins[7],pins[6]];
   try{return {pins,old:fromPairs(pins,pattern),form:[1n,0n,1n],perms:rotations(pins),images:(x,y,h)=>stages([x,y]).map(([a,b])=>[a,b,h])};}catch(e){if(!String(e).includes('pattern isometry'))throw e;}
  }
 }
 throw Error('unable to label the two square anchors');
}
module.exports={model597,model1562,fromPairs,rotations};
