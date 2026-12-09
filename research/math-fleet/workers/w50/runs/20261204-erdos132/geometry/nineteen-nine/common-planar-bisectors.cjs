'use strict';

// Signs of an affine linear function on a strictly convex polygon. Entry 0,1,2
// represents <,=,> respectively. Bit positions are vertices of the polygon.
const libraries=new Map();
function signWords(n){
 if(libraries.has(n))return libraries.get(n);
 const full=(1<<n)-1,set=new Map();
 function add(less,equal){set.set(less+':'+equal,[less,equal,full&~(less|equal)]);}
 for(let a=0;a<n;a++){
  let arc=0;
  for(let k=0;k<=n;k++){
   add(arc,0);
   if(k<n){const z=1<<((a+n-1)%n);add(arc,z);add(full&~(arc|z),z);}
   if(k<n-1){const z=(1<<((a+n-1)%n))|(1<<((a+k)%n));add(arc,z);add(full&~(arc|z),z);}
   arc|=1<<((a+k)%n);
  }
 }
 const words=[...set.values()];libraries.set(n,words);return words;
}
function supported(p,words){
 const n=p.length,full=(1<<n)-1,ban=[0,0,0],all=p.reduce((s,v,i)=>s+(v===7?0:1),0);
 if(all<2)return p.slice();
 for(let i=0;i<n;i++)for(let k=0;k<3;k++)if(!(p[i]>>k&1))ban[k]|=1<<i;
 const sum=[0,0,0];
 for(const w of words){if((w[0]&ban[0])||(w[1]&ban[1])||(w[2]&ban[2]))continue;
  sum[0]|=w[0];sum[1]|=w[1];sum[2]|=w[2];
  if((sum[0]|ban[0])===full&&(sum[1]|ban[1])===full&&(sum[2]|ban[2])===full)return p.slice();
 }
 return p.map((_,i)=>(sum[0]>>i&1)|((sum[1]>>i&1)<<1)|((sum[2]>>i&1)<<2));
}
function make(n,orders){
 const idx=Array.from({length:n},()=>[]),pairs=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){idx[a][b]=idx[b][a]=pairs.length;pairs.push([a,b]);}
 const polys=orders.map(o=>[o,signWords(o.length)]),hi=m=>1<<(31-Math.clz32(m)),lo=m=>m&-m;
 function grade(dom){
  const signs=pairs.map(()=>Array(n).fill(7));let changed,any=false,updates=0;
  do{changed=false;
   for(let k=0;k<pairs.length;k++){
    const [a,b]=pairs[k],row=signs[k];row[a]=1;row[b]=4;
    for(let x=0;x<n;x++)if(x!==a&&x!==b){const u=dom[idx[a][x]],v=dom[idx[b][x]];
     row[x]&=(lo(u)<hi(v)?1:0)|(u&v?2:0)|(hi(u)>lo(v)?4:0);if(!row[x])return {ok:false,rule:'bisector-site'};}
    for(const [o,words]of polys){const p=o.map(j=>row[j]),q=supported(p,words);
     for(let j=0;j<o.length;j++){if(!q[j])return {ok:false,rule:'bisector-hull'};if(q[j]!==p[j]){row[o[j]]=q[j];changed=true;}}}
    for(let x=0;x<n;x++)if(x!==a&&x!==b){const i=idx[a][x],j=idx[b][x],u=dom[i],v=dom[j],s=row[x];
     const U=((s&1)?u&(hi(v)-1):0)|((s&2)?u&v:0)|((s&4)?u&~(2*lo(v)-1):0);
     const V=((s&1)?v&~(2*lo(u)-1):0)|((s&2)?u&v:0)|((s&4)?v&(hi(u)-1):0);
     if(!U||!V)return {ok:false,rule:'bisector-rank'};
     if(U!==u||V!==v){dom[i]=U;dom[j]=V;changed=true;any=true;updates++;}}
   }
  }while(changed);
  return {ok:true,changed:any,updates,signs};
 }
 return grade;
}
module.exports={signWords,supported,make};
