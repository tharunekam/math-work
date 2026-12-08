"use strict";
function checkNeighbors(root,shellGaps){
 const rows=[0,1].map(p=>({parity:p,all:0,protected:0,protected_correct:0,global_ties:0,global_lower_closer:0,global_higher_closer:0,testable:0,exact_formula:0,classes:{},min_index_or_gap_exceptions:0}));
 const results=shellGaps(root,({f,parity,value,dl,dr})=>{
   const o=rows[parity];o.all++;
   if(dl===null||dr<dl)o.global_higher_closer++;else if(dl===dr)o.global_ties++;else o.global_lower_closer++;
   const [i,j]=value.first,ordinary=i<=2*j,k=ordinary?i:j,gap=Math.abs(i-2*j),protectedCase=Math.min(i,j)>=6&&gap>=68;
   if(k<6){o.min_index_or_gap_exceptions++;return;}
   o.testable++;const d=[3,2,1][k%3],e=[3,1,2][k%3],pow=x=>ordinary?x:x*x;
   const before=pow(f[k])-pow(f[k-d]),after=pow(f[k+e])-pow(f[k]);
   if(before===dl&&after===dr)o.exact_formula++;
   if(!protectedCase){o.min_index_or_gap_exceptions++;return;}
   o.protected++;
   if(value.count!==1||before!==dl||after!==dr||((dl===dr)!==(ordinary&&k%3===1))||dl>dr)throw Error("exact neighbor classification");
   o.protected_correct++;
   const key=(ordinary?"ordinary":"squared")+"-"+k%3;o.classes[key]=(o.classes[key]||0)+1;
 });
 for(const v of rows){if(v.all!==v.protected+v.min_index_or_gap_exceptions||v.protected!==v.protected_correct)throw Error("census");}
 return {m:String(root),source:"stream of every same-parity eligible shift through the next member above 2m",rows};
}
if(typeof module!=="undefined")module.exports={checkNeighbors};
