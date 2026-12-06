"use strict";
function shiftParent(src){
 const outer='namespace MathFleet.W114.ZeroThree.Branch61Compact\n',end='end MathFleet.W114.SmallForest';
 const i=src.indexOf(outer),j=src.indexOf(end,i);
 if(i<0||j<0)throw Error("Missing outer finite tree");
 let count=0,direct=0;
 const middle=src.slice(i,j).replace(/(private lemma [\w]+ : V )0x([\da-f]+)/g,(_,head,ds)=>{
   const code=BigInt("0x"+ds);if(code%64n<3n)throw Error("Boundary below the level shift");count++;
   return head+"0x"+(code-2n).toString(16);
 }).replace(/(private lemma cut\d+ : Fact \()(\d+),/g,(_,head,l)=>{direct++;return head+(Number(l)-2)+","})
   .replace(/\b(Derives|Valid|Fits) (\d+) /g,(_,n,l)=>n+" "+(Number(l)-2)+" ")
   .replace(/\bclosed_(\d+)_(\d+)_0_/g,(_,l,b)=>"closed_"+(Number(l)-2)+"_"+b+"_0_");
 if(count!==167||direct!==4)throw Error("Changed an unexpected number of outer cut states");
 let out=src.slice(0,i)+middle+src.slice(j);
 const a=out.indexOf('theorem closed_45_47_1_268435456_13_19_31_43_47'),b=out.indexOf('end MathFleet.W114.Branch47Upper',a);
 if(a<0||b<0)throw Error("Missing 45-level corollary");
 out=out.slice(0,a)+out.slice(b);
 out=out.replace('private theorem more : ∀','theorem fuelSucc : ∀');
 const tail='theorem OMA.solution :';
 if(out.split(tail).length!==2)throw Error("Registered target changed");
 out=out.replace(tail,
  'theorem MathFleet.W114.optimal43 : MathFleet.W114.Derives 44 43 2 16777216 {13,19,31,43} :=\n'+
  '  MathFleet.W114.SmallForest.finish43 MathFleet.W114.Branch47Upper.optimal47\n\n'+tail);
 const old='  exact MathFleet.W114.SmallForest.finish43\n    MathFleet.W114.Branch47Upper.closed_45_47_1_268435456_13_19_31_43_47';
 if(out.split(old).length!==2)throw Error("Missing final original witness invocation");
 out=out.replace(old,'  exact MathFleet.W114.Branch47Upper.fuelSucc (MathFleet.W114.Branch47Upper.fuelSucc MathFleet.W114.optimal43)');
 return out;
}
module.exports={shiftParent};