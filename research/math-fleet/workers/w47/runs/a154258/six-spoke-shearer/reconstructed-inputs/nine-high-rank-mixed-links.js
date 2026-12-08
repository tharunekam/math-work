"use strict";
const {makeNine}=require("./nine-support-geometry.js");
function highMixed(read){
 const P=[7,11,13,17,19,23,29,31],old=read("all-seven-eight-cover.json").filter(z=>z.U.length===8);
 const pure=read("all-eight-links-to-37.json"),front=read("mixed-37-exponent-frontier.json"),{regions,width}=makeNine(read);
 const fractions=[{model:"pure tower and all eight low pairs",starts:null,num:pure.all_links.pure_tower_minimum_num,den:pure.denominator},
 ...front.map(r=>({model:"pure tower, eight low pairs and high mixed powers",starts:r.starts,num:r.survivor_numerator,den:r.survivor_denominator}))];
 const out=[];
 for(const o of old){
  const p=o.p,cost=[];
  for(let mask=1;mask<256;mask++){
   const S=P.filter((_,i)=>mask&1<<i);if(S.length<2)continue;
   const comp=P.filter((_,i)=>!(mask&(1<<i))),w=[0,1].map(h=>comp.reduce((a,q)=>a*BigInt(q*q-width[p+","+q][h]),1n));
   const choices=regions[p+"/"+S.concat(37).join(",")].map(v=>BigInt(v[0])*w[0]+BigInt(v[1])*w[1]);
   const max=choices.reduce((a,b)=>a>b?a:b);
   cost.push({mask,S,k:S.length,value:max});
  }
  for(const f of fractions){
   const den=BigInt(f.den),num=BigInt(f.num),base=1369n*BigInt(o.matching_bound)*num;
   const grid=1369n*BigInt(o.grid)*den;let selected=null;
   for(let k=2;k<=8;k++){
    const needed=cost.filter(c=>c.k>=k),total=needed.reduce((t,c)=>t+c.value,0n);
    const margin=base-total*den;if(margin<=0n)continue;
    const original=needed.map(c=>c.mask);
    const next=cost.filter(c=>c.k===k-1).sort((a,b)=>a.value>b.value?-1:a.value<b.value?1:0);
    let extra=0,spent=0n;for(const c of next){if((spent+c.value)*den>=margin)break;spent+=c.value;extra++;}
    const ascending=next.slice().reverse();let count=0,cheap=0n;
    for(const c of ascending){if((cheap+c.value)*den>=margin)break;cheap+=c.value;count++;}
    selected={first_core_rank:k,active_first_layer_supports:original,first_layer_charge:String(total),survival_num:String(margin),survival_den:String(grid),
      any_additional_previous_rank:extra,cheapest_previous_rank:ascending.slice(0,count).map(x=>x.mask)};
    // Reverse-order independent addition of the charges and direct width ratio cancellation.
    let audited=0n;for(const c of needed.slice().reverse()){
     const all=[0,1].map(h=>P.reduce((v,q)=>v*BigInt(q*q-width[p+","+q][h]),1n));
     const inside=[0,1].map(h=>c.S.reduce((v,q)=>v*BigInt(q*q-width[p+","+q][h]),1n));
     for(let h=0;h<2;h++)if(all[h]%inside[h])throw Error("grid division");
     const z=regions[p+"/"+c.S.concat(37).join(",")].map(v=>BigInt(v[0])*(all[0]/inside[0])+BigInt(v[1])*(all[1]/inside[1]));
     audited+=z.reduce((a,b)=>a>b?a:b);
    }
    if(audited!==total||margin!==base-den*audited)throw Error("charge replay");break;
   }
   if(!selected)throw Error("no positive family");
   out.push({parity:p,model:f.model,starts:f.starts,...selected});
  }
 }return out;
}
module.exports={highMixed};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const z=highMixed(read);if(JSON.stringify(z)!==JSON.stringify(read("nine-high-rank-mixed-links.json")))throw Error("different margins");
 for(const row of z)console.log(row.parity,row.first_core_rank,row.active_first_layer_supports.length,row.survival_num+"/"+row.survival_den);}
