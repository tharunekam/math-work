function verify(){
 const g=e=>e+(Math.min(e,253));
 if(g(270)!==523)throw Error("lower ordinary counts");
 const minimumHoles=[27,30,30],high=minimumHoles.map((h,i)=>2*(273+i)-h);
 if(Math.max(...high)>523)throw Error("high ordinary counts");
 const sums=[];
 for(let k=0;k<=15;k++){if(218*k+217*(15-k)>=12*272){
   const bound=418*k+420*(15-k);if(bound>=12*524)throw Error("E272");sums.push([k,bound]);}}
 const balanced=[];for(let p=46;p<=47;p++)for(let h=0;h<=14;h++){
   let a=p-46,b=p-h-43;if(a+b===1&&b>=0)balanced.push([p,h,2*p-h]);}
 if(JSON.stringify(balanced)!==JSON.stringify([[46,2,90],[47,4,90]]))throw Error("balance");
 const g16=Math.floor(16*523/13),g17=Math.floor(17*g16/14);
 if(g16!==643||g17!==780)throw Error("heredity");
 const three=[3,...Array(15).fill(6),7],incident={};
 for(const d of new Set(three)){const rows=three.slice();rows.splice(rows.indexOf(d),1);rows.sort((a,b)=>a-b);
 const f=d*(d-1)/2+rows.slice(0,14-d).reduce((s,w)=>s+w-1,0);
 if(f<=120-70)throw Error("two-blank case");incident[d]=f;}
 return {highOrdinary:high,e272:sums,balanced,transfer:[523,g16,g17],oneThreeMinimumForksAtTwoBlanks:incident,threeVerticesEraseAtLeast:3*3-3};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));