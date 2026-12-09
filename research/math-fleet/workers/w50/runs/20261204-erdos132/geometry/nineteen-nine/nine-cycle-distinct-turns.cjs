'use strict';
const P=require('../../certificates/nine-core-nine/moving520/polynomial.js');
const {fieldRecord}=require('../../certificates/eight-core-nine/moving/grade.js');
const {candidates,grade}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const word='345885321368865257887345881368257341'.split('').map(s=>Number(s)-1);
function model(){
 const {one,S,scale,sub,add,square,mul}=P,den=scale(mul(S,sub([2n],S)),6);
 const X=scale(mul(S,[4n,-2n,-3n]),3),Y=mul(sub([2n],S),[2n,-2n,-1n]);
 const f=P.primitive(sub(add(square(sub(X,den)),scale(square(Y),3)),square(mul(den,add(one,S)))));
 if(f.join(',')!==P.mul([2n,1n,2n],[2n,-7n,0n,2n,2n]).join(','))throw Error('coordinate factor');
 const h=scale(den,4),t=mul(den,S),pins=Array(9);
 // Coordinates (x,y) mean (x,sqrt(3)y). All are scaled by 4*den.
 pins[0]=[h,[]];pins[3]=[scale(den,-2),scale(den,2)];pins[6]=[scale(den,-2),scale(den,-2)];
 pins[4]=[scale(t,-4),[]];pins[1]=[scale(t,2),scale(t,2)];pins[7]=[scale(t,2),scale(t,-2)];
 pins[5]=[scale(X,4),scale(Y,4)];pins[8]=[scale(add(X,scale(Y,3)),-2),scale(sub(X,Y),2)];
 pins[2]=[scale(sub(scale(Y,3),X),2),scale(add(X,Y),-2)];
 const fs=['2','-7','0','2','2'],poly=fs.map(BigInt),all=[],old=[];let k=0;
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const [a,b]=pins[i],[c,d]=pins[j],L=add(square(sub(a,c)),scale(square(sub(b,d)),3)),r=word[k++];
  if(old[r]&&P.remainder(sub(L,old[r]),poly).length)throw Error('additional incompatible label '+r);
  old[r]=L;all.push(L);
 }
 return {pins,old,fs};
}
function run(){
 const m=model(),r=fieldRecord(m,m.fs);let prime=100003;
 for(let j=0;j<12;j++){const c=candidates(word,r,prime);
  try{const injectivity=verifyFibers(word,r,c);return {record:r,prime:c.p,root:c.z,sites:c.nonpins.length,injectivity,hist:grade(c)};}
  catch(e){if(!/collapsed|collide|mismatch|singular modular divisor/.test(String(e)))throw e;prime=c.p+1;}
 }throw Error('no faithful field');
}
module.exports={model,run};if(require.main===module)console.log(JSON.stringify(run()));
