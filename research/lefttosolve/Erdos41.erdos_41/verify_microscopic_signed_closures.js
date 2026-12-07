// Run with node verify_microscopic_signed_closures.js.
"use strict";
function records(row,h) {
 const z=[]; function f(indices,start) {
  if(indices.length<h){for(let j=start;j<row.length;j++)f(indices.concat(j),j+1);return;}
  for(let v=0;v<(1<<h);v++) {let type=0,x=0,mask=0;
   for(let k=0;k<h;k++){let pos=(v>>k)&1;type+=pos;x+=(2*pos-1)*row[indices[k]];mask|=1<<indices[k];}
   z.push({type,x,mask});
  }
 } f([],0);return z;
}
const A=[0,4,7,27,32,93,137,212,355,500,667,864], rows=[];
for(const [row,h] of [[A,3],[[0,1,5,25,125,625,3125,15625],4]]) {
 const rec=records(row,h),sets=Array.from({length:h+1},()=>new Map());
 for(const r of rec){if(sets[r.type].has(r.x))throw Error("improper label decoding");sets[r.type].set(r.x,r.mask);}
 const shifts=new Map();let overlappingPairs=0,peak=0;
 for(let i=0;i<rec.length;i++)for(let j=0;j<rec.length;j++){if(i===j||!(rec[i].mask&rec[j].mask))continue;
 const key=rec[i].type+"/"+rec[j].type+"/"+(rec[i].x-rec[j].x);
 const c=(shifts.get(key)||0)+1;shifts.set(key,c);peak=Math.max(peak,c);overlappingPairs++;
 }
 rows.push({h,sites:row.length,proper_records:rec.length,overlapping_ordered_pairs:overlappingPairs,maximum_at_one_shift_and_pair_of_types:peak});
}
const signed=records(A,3).filter(r=>r.type===2).sort((a,b)=>a.x-b.x);
let example;
for(let i=0;i+2<signed.length&&!example;i++){
 const sites=signed.slice(i,i+3),w=sites[2].x-sites[0].x+1;
 if(w>50)continue;let seen=0,good=true;for(const v of sites){if(seen&v.mask)good=false;seen|=v.mask;}if(!good)continue;
 const hist=new Array(8).fill(0);for(let r=0;r<1<<A.length;r++){let i=0;sites.forEach((v,j)=>{if((v.mask&r)===v.mask)i|=(1<<j);});hist[i]++;}
 for(let k=0;k<8;k++){let u=k,bits=0;while(u){bits+=u&1;u>>=1;}const expected=7**(3-bits)*2**(A.length-9);
 if(hist[k]!==expected)throw Error("quenched local label masks not independent");}
 example={start:sites[0].x,width:w,labels:sites.map(t=>t.x),source_masks:sites.map(t=>t.mask),all_4096_thinnings:hist};
}
if(!example)throw Error("no three-label window");
console.log(JSON.stringify({rows,independent_window:example}));
