"use strict";
const {makeBoxCaps}=require("./torus-characteristic-bounds.js");
function allFreeCensus(inputs,screen,options={}){
 const vertices=inputs.vertices,table=Object.fromEntries(inputs.support_caps.map(z=>[z.S.join(","),[z.mode1,z.mode3]]));
 const screens=new Map(screen.groups.map(z=>[z.support.join(","),z])),cap=makeBoxCaps(),memos=new Map(),rows=[];
 function maxExtras(list,r,exhaustive){
  if(!exhaustive)return list.filter(x=>x>0n).sort((a,b)=>a>b?-1:a<b?1:0).slice(0,r).reduce((a,b)=>a+b,0n);
  let best=0n;function visit(i,k,sum){if(i===list.length){if(sum>best)best=sum;return;}visit(i+1,k,sum);if(k<r)visit(i+1,k+1,sum+list[i]);}
  visit(0,0,0n);return best;
 }
 function region(S,j,independent){const key=S.join(","),cache=key+"/"+j+"/"+independent;
  if(memos.has(cache))return memos.get(cache);const D=S.reduce((a,b)=>a*b,1),group=screens.get(key),r=table[key];
  if(!group||!r)throw Error("missing support "+key);let side=0n,joint=0n;
  for(const [i,m] of group.modes.entries()){
   const bulk=cap(D,D,m.mode,j,m.lower,false),es=m.hits.map(p=>cap(D,D,m.mode,j,p,!options.wronskianOnly));
   const cost=k=>BigInt(r[i])*BigInt(bulk[k])+maxExtras(es.map(a=>BigInt(a[k])-BigInt(bulk[k])),r[i],independent);
   side+=cost("side");joint+=cost("joint");
  }
  const v=[side,joint];memos.set(cache,v);return v;
 }
 for(let outer=0;outer<2**vertices.length;outer++){const U=vertices.filter((_,i)=>outer & 1<<i);if(U.length!==6)continue;
  for(const j of [0,1,2,3,4,5]){const p=j%3===0?0:1,width=Array.from({length:2},(_,h)=>U.map(q=>BigInt(q*q-inputs.singleton_loss[[p,q].join(",")][h])));
   if(width.some(a=>a.some(x=>x<1n)))throw Error("nonpositive singleton width");
   const N=width.reduce((a,q)=>a+q.reduce((x,y)=>x*y,1n),0n);let sum=0n,separate=0n,terms=0;
   for(let mask=1;mask<64;mask++){const S=U.filter((_,i)=>mask & 1<<i);if(S.length<2)continue;terms++;
    const [side,joint]=region(S,j,false),[s2,t2]=region(S,j,true);
    if(s2!==side||t2!==joint)throw Error("exceptional subset maxima differ");
    const w=width.map(z=>z.reduce((a,b,i)=>(mask & 1<<i)?a:a*b,1n));
    const high=w[0]>w[1]?w[0]:w[1],low=w[0]>w[1]?w[1]:w[0],a=side<joint?side:joint,b=side<joint-a?side:joint-a;
    const first=high*a+low*b;sum+=first;
    const wx=width.map(z=>z.reduce((a,b)=>a*b,1n)/S.reduce((a,q)=>a*z[U.indexOf(q)],1n));
    const capped=t2<2n*s2?t2:2n*s2,xmax=capped<s2?capped:s2,xmin=capped>s2?capped-s2:0n;
    const corners=[xmin,xmax].map(x=>x*wx[0]+(capped-x)*wx[1]),other=corners[0]>corners[1]?corners[0]:corners[1];
    if(other!==first)throw Error("support corner check");separate+=other;
   }
   if(terms!==57||separate!==sum)throw Error("coverage");
   rows.push({U,j,parity:p,grid:String(N),invalid_upper:String(sum),survivors:String(N-sum)});
  }
 }
 return {supports:table?Object.keys(table).length:0,rows};
}
module.exports={allFreeCensus};
if(require.main===module){const path=require("node:path"),fs=require("node:fs"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const z=read("all-free-six-cover.json"),v=allFreeCensus(read("support-and-singletons.json"),read("torus-split-16384.json"),z.options);
 if(JSON.stringify(v)!==JSON.stringify(z.census)||v.rows.length!==168||v.rows.some(r=>BigInt(r.survivors)<=0n))throw Error("all-free cover");
 console.log(v.rows.length,v.rows.reduce((a,r)=>BigInt(a.survivors)*BigInt(r.grid)<BigInt(r.survivors)*BigInt(a.grid)?a:r));}
