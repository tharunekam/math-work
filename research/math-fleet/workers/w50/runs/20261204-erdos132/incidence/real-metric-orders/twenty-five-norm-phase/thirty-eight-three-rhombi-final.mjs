import {createInterface} from "node:readline";
const norm=(a,b)=>((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)%5;
const counts={charts:0,nonmedian:0,median:0},placements=new Map();
for await(const line of createInterface({input:process.stdin,crlfDelay:Infinity})){
 if(!line.trim())continue;
 const {U,R,T2,T1,marked,angles,exactSlack,allowed,W}=JSON.parse(line);
 const num=m=>m.toString(2).replaceAll("0","").length;
 if(U.length!==18||T1||num(R)!==3||num(T2)!==1||num(marked)!==13||num(angles)!==1||!exactSlack||!allowed)throw Error("unexpected chart");
 const V=U.filter((_,i)=>R>>i&1),h=norm(V[0],V[1]);
 if(norm(V[0],V[2])!==h||norm(V[1],V[2])!==h)throw Error("rhombi not in one residue bank");
 const types={};for(let i=0;i<U.length;i++)for(let j=0;j<i;j++)if(norm(U[i],U[j])===h){
  const kind=i=>R>>i&1?"R":T2>>i&1?"S":angles>>i&1?"V":"T",t=[kind(i),kind(j)].sort().join("");
  types[t]=(types[t]||0)+1;
 }
 const forms=[];
 for(const sig of [0,1]){if(!(allowed&(sig?992:31)))continue;
 const nonmedian=Boolean((sig?18:12)&(1<<h));let cap=0;
 if(nonmedian){if(W[h]>=8*57)throw Error("eighth cross level unscreened");
 for(const [t,m] of Object.entries(types))cap+=m*(t==="SV"?6:1);
 const extra=2*(types.ST||0)+6*(types.SV||0);if(extra>=57)throw Error("exceptional seventh frequent");
 counts.nonmedian++;forms.push("nonmedian");
 }else{if(W[h]>=7*57)throw Error("seventh median level unscreened");
 for(const [t,m] of Object.entries(types))cap+=m*(t==="SV"?6:t==="RR"||t==="RV"?2:1);
 counts.median++;forms.push("median");
 }if(cap>=57)throw Error("uncut physical hue");
 }
 counts.charts++;const id=[U.join(),R,T2,T1].join("/");const modes=placements.get(id)||new Set();for(const v of forms)modes.add(v);placements.set(id,modes);
}
const kinds={};for(const m of placements.values()){const k=[...m].sort().join();kinds[k]=(kinds[k]||0)+1;}
if(counts.charts!==115||placements.size!==42||kinds.nonmedian!==40||kinds.median!==2)throw Error("input coverage");
console.log(JSON.stringify({placements:placements.size,kinds,...counts,surviving:0},null,2));
