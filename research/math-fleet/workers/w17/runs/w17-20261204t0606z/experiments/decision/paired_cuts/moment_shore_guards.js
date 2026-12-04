#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verifyShoreMoments(d,profiles){
 const ck=(ok,m)=>{if(!ok)throw Error(m)};
 const V=Array.from({length:16},(_,i)=>i),all=65535,D=BigInt(d.weights_denominator),B=BigInt(d.denominator),a=d.weights.map(BigInt);
 ck(D===1240n&&B===62000n&&a.join(",")==="5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5","wrong model");
 const N=V.map(i=>V.reduce((m,j)=>m+(literalAdj(i,j)?1<<j:0),0)),M=V.map(()=>Array(16));
 const E=V.flatMap(i=>V.filter(j=>i<j&&literalAdj(i,j)).map(j=>[i,j]));
 let k=0; for(const i of V)for(let j=i;j<16;j++)M[i][j]=M[j][i]=BigInt(d.M_upper_triangle_row_order[k++]);
 const sum=a=>a.reduce((x,y)=>x+y,0n),bits=m=>V.filter(i=>m>>i&1),mass=m=>sum(bits(m).map(i=>a[i]));
 ck(k===136&&d.M_upper_triangle_row_order.length===k&&V.every(i=>sum(M[i])*D===a[i]*B),"marginal");
 const independent=[];for(let I=0;I<=all;I++)if(bits(I).every(v=>!(N[v]&I)))independent.push(I);
 const pairs=[],max=[];for(const I of independent)for(const J of independent)if(I<J&&!(I&J)){
  pairs.push([I,J]);if(bits(all^(I|J)).every(v=>(N[v]&I)&&(N[v]&J)))max.push([I,J]);
 }
 ck(E.length===41&&independent.length===443&&max.length===354&&new Set(max.flat()).size===192,"literal shores");
 function analyze(f,den){
  const q=sum(E.map(([i,j])=>2n*f(i,j))),p=new Map;
  for(const I of independent){
   const v=sum(E.filter(([i,j])=>!(I>>i&1)&&!(I>>j&1)).map(([i,j])=>2n*f(i,j)));
   ck(v===q-2n*sum(bits(I).map(i=>sum(bits(N[i]).map(j=>f(i,j))))),"independent endpoint identity");p.set(I,v);
  }
  function minimum(set){let z=null;for(const [I,J]of set){const x=p.get(I),y=p.get(J),v=x<y?y:x;if(z===null||v<z[0])z=[v,I,J,x,y];}return z;}
  const best=minimum(max);ck(best[0]===minimum(pairs)[0]&&25n*best[0]>2n*den,"failed shore guard");
  let prod=null,cap=null;for(const I of independent){const T=all^(I|bits(I).reduce((n,i)=>n|N[i],0)),x=mass(I),y=mass(T);
    const j=10n*sum(bits(I).map(i=>sum(bits(T).map(j=>f(i,j)))))-y*(den/D);
    if(prod===null||j>prod[0])prod=[j,I,T];if(50n*x>=11n*D&&(cap===null||x+y>cap[0]))cap=[x+y,I,T];
  }
  ck(25n*prod[0]<10n*den&&2n*cap[0]<D,"independent exterior");
  const pivot=11,I=25663,J=all^(I|1<<pivot);
  function Qmask(s){const K=s&N[pivot];
    return sum(E.filter(([i,j])=>(s>>i&1)&&(s>>j&1)).map(([i,j])=>2n*f(i,j)))+mass(K)*(den/D)-2n*sum(bits(K).map(i=>sum(bits(s).map(j=>f(i,j)))));
  }
  return {denominator:String(den),minimum_max_endpoint_num:String(best[0]),masks:best.slice(1,3),endpoint_nums:best.slice(3).map(String),
    all_strict:true,independent_product_max_num_over_10den:String(prod[0]),product_masks:prod.slice(1),max_Mantel_capacity_num_over_1240:String(cap[0]),
    mask25663_pivot11_nums:[String(Qmask(I)),String(Qmask(J))]};
 }
 const pseudo=analyze((i,j)=>M[i][j],B),truth=analyze((i,j)=>a[i]*a[j],D*D);
 const out={all_unordered_disjoint_independent_pairs_including_empty:pairs.length,maximal_pairs:max.length,distinct_shores:new Set(max.flat()).size,pseudomatrix:pseudo,true_product:truth};
 if(profiles){ck(profiles.length===62014,"bank length");let hits=0;for(const p of profiles)if(p.every(([m,h])=>1000n*mass(m)>=D*BigInt(h)))hits++;
  ck(hits===0,"bank hit");out.profile_count=profiles.length;out.profile_hits=hits;}
 return out;
}
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("fs"),zl=require("zlib"),data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const bank=process.argv[3]?JSON.parse(zl.gunzipSync(fs.readFileSync(process.argv[3]))):null;
 console.log(JSON.stringify(verifyShoreMoments(data,bank),null,2));
}
