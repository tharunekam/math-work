"use strict";
function extendedCensus(P,loss,regions){
 const results=[];
 for(let outer=1;outer<2**P.length;outer++){
  const U=P.filter((_,i)=>outer&1<<i);if(U.length<7)continue;
  for(const p of [0,1]){
   const end=2**U.length-1,width=[0,1].map(h=>U.map(q=>BigInt(q*q-loss[[p,q].join(",")][h]))),
   weights=Array.from({length:end+1},(_,s)=>width.map(v=>v.reduce((a,b,i)=>s&1<<i?a*b:a,1n))),shapes=Array.from({length:end+1},()=>[]),
   supports=Array.from({length:end+1},(_,i)=>i).filter(s=>s&(s-1));
   for(const s of supports){const key=p+"/"+U.filter((_,i)=>s&1<<i).join(",");shapes[s]=regions[key].map(v=>v.map(BigInt));}
   let margin=null;
   for(let V=0;V<end;V++)for(const h of [0,1]){let total=0n;
    for(let s=V;s;s=(s-1)&V){if(!shapes[s].length)continue;const v=shapes[s].map(a=>a[h]).reduce((a,b)=>a>b?a:b);total+=v*weights[V^s][h];}
    const N=weights[V][h],left=N-total;if(left<=0n)throw Error("proper subgrid positivity");
    if(!margin||left*margin.den<margin.num*N)margin={mask:V,side:h,num:left,den:N};
   }
   function extrema(fam,remaining){const w=weights[remaining];let lo=null,hi=null;
    function go(i,a,b){if(i===fam.length){const z=a*w[0]+b*w[1];if(lo===null||lo>z)lo=z;if(hi===null||hi<z)hi=z;return;}
      for(const [x,y] of shapes[fam[i]])go(i+1,x*a,y*b);}
    go(0,1n,1n);return fam.length%2?hi:lo;
   }
   // Increasing support indices enumerate each disjoint matching once.
   const first=[0n,0n,0n,0n],counts=[0,0,0,0];
   function ascending(start,rem,selected){const k=selected.length;first[k]+=extrema(selected,rem);counts[k]++;if(k===3)return;
    for(let j=start;j<supports.length;j++){const s=supports[j];if((s&rem)===s)ascending(j+1,rem^s,[...selected,s]);}}
   ascending(0,end,[]);
   // Separately decide whether the least uncovered coordinate stays unused
   // or belongs to the next block, without any comparison of support indices.
   const second=[0n,0n,0n,0n],other=[0,0,0,0];
   function anchor(avail,untaken,selected){
    if(!avail||selected.length===3){const k=selected.length;second[k]+=extrema(selected,untaken|avail);other[k]++;return;}
    const low=avail&-avail;anchor(avail^low,untaken|low,selected);
    for(let s=avail;s;s=(s-1)&avail)if(s&low&&shapes[s].length)anchor(avail^s,untaken,[...selected,s]);
   }
   anchor(end,0,[]);
   if(first.some((v,i)=>v!==second[i]||counts[i]!==other[i]))throw Error("independent matching enumeration");
   const N=first[0],union=N-first[1],survive=union+first[2]-first[3];
   results.push({U,p,counts,terms:first.map(String),grid:String(N),union_bound:String(union),matching_bound:String(survive),
    minimum_proper_side_margin:{mask:margin.mask,side:margin.side,num:String(margin.num),den:String(margin.den)}});
  }
 }
 return results;
}
module.exports={extendedCensus};
if(require.main===module){const path=require("node:path"),fs=require("node:fs"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),s=read("support-and-singletons.json"),z=extendedCensus(s.vertices,s.singleton_loss,read("all-eight-frontiers.json"));
 if(JSON.stringify(z)!==JSON.stringify(read("all-seven-eight-cover.json"))||z.length!==18||z.some(a=>BigInt(a.matching_bound)<=0n))throw Error("seven/eight cover");console.log(z.length,z.slice(-2));}
