#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verifyPSDExclusion(cert) {
 const chk=(b,msg)=>{if(!b)throw Error(msg)};
 const V=Array.from({length:16},(_,i)=>i),D=BigInt(cert.weight_denominator),D2=D*D,a=cert.weights.map(BigInt),full=65535;
 chk(D===1240n&&a.join(",")==="5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5","unexpected rational anchor");
 const N=V.map(i=>V.reduce((m,j)=>m+(literalAdj(i,j)?1<<j:0),0)),E=V.flatMap(i=>V.filter(j=>j>i&&literalAdj(i,j)).map(j=>[i,j]));
 const bits=m=>V.filter(i=>(m>>i)&1),sum=z=>z.reduce((a,b)=>a+b,0n),mass=m=>sum(bits(m).map(i=>a[i]));
 const p=Array.from({length:16},()=>Array(16).fill(0n)),G=V.map(()=>0n);let C=0n,gap=D,baseRows=0;
 // In the multiplier identity, all LHS moment columns must cancel. The tangent to
 // -<v,w>^2 at a/D majorizes the RHS globally. C+G.w is D^2 times that affine RHS.
 const types={};
 for(const [tag,multip]of cert.integer_multipliers){
   const [kind,i,j]=tag,t=BigInt(multip);
   chk(kind==='row'||t>=0n,"negative inequality multiplier");
   types[kind]=(types[kind]||0)+1;
   const qm=(u,v,x=1n)=>{p[Math.min(u,v)][Math.max(u,v)]+=t*x;};
   const g=(u,k)=>{G[u]+=t*k*D2;};
   const c=k=>{C+=t*k*D2;};
   function mask(I,k){
     chk(Number.isInteger(I)&&I>=0&&I<=full&&V.includes(k)&&!(I>>k&1),"guard form");
     const lo=D/2n-mass(I),hi=a[k]-lo;
     chk(lo>=0n&&hi>=0n,"guard sign");
     gap=lo<gap?lo:gap;gap=hi<gap?hi:gap;
     for(const [u,v] of E)if(I>>u&1&&I>>v&1)qm(u,v,-2n);
     const K=I&N[k];
     for(const u of bits(K)){g(u,1n);for(const v of bits(I))qm(u,v,2n);}
     chk(D2%25n===0n,"scale");C-=t*(D2/25n);
   }
   switch(kind){
   case 'row':for(const v of V)qm(i,v);g(i,1n);break;
   case 'nonneg':qm(i,j,-1n);break;
   case 'indep':chk(bits(j).every(v=>!(N[v]&j)),"independent set");for(const v of bits(j))qm(i,v,5n);g(i,2n);break;
   case 'core':for(let v=0;v<8;v++)qm(i,v,2n);g(i,1n);break;
   case 'balance':for(const v of bits(38144))qm(i,v);for(const v of bits(27136))qm(i,v,-1n);break;
   case 'cap':qm(i,j,80n);g(a[i]<a[j]?i:j,17n);break;
   case 'cap_product':qm(i,j,-6400n);c(289n);g(i,-1360n);g(j,-1360n);break;
   case 'tangent':qm(i,i,-400n);c(BigInt(j*j));g(i,BigInt(-40*j));break;
   case 'density':for(const [u,v]of E)qm(u,v,-50n);c(-4n);break;
   case 'single':mask(i,j);break;
   case 'pair':mask(i,j);mask(full^(i|1<<j),j);break;
   case 'psd':{
     const v=i.map(BigInt);chk(v.length===16&&sum(v)===0n,"integer zero-sum direction");
     const z=sum(V.map(u=>v[u]*a[u]));
     for(const u of V)for(let k=u;k<16;k++)qm(u,k,-v[u]*v[k]*(u===k?1n:2n));
     C+=t*z*z;for(const u of V)G[u]-=2n*t*z*v[u]*D;
     break;}
   default:throw Error("unknown row "+kind);}
 }
 chk(p.every(r=>r.every(n=>n===0n)),"nonzero combined moment column");
 const H=D*C+sum(V.map(i=>a[i]*G[i]));
 chk(H<0n,"no contradiction");
 const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){const b=x%y;x=y;y=b}return x;};
 const frac=(x,y)=>{const d=gcd(x,y);return [x/d,y/d];};
 const ratio=(x,y)=>frac(x,y).map(String).join("/");
 let mn=G[0],mx=G[0];for(const z of G){if(z<mn)mn=z;if(z>mx)mx=z;}
 const R=frac(-2n*H,D*(mx-mn)),K=frac(2n*gap,D);
 const rho=R[0]*K[1]<K[0]*R[1]?R:K;
 return {finite_graph_edges:E.length,coefficients:cert.integer_multipliers.length,rows_by_type:types,all_moment_columns_zero:true,
   anchored_tangent_rhs_num:String(H),anchored_tangent_rhs_den:String(D**3n),
   smallest_guard_distance:String(gap)+"/"+D,affine_L1_radius:R.map(String).join("/"),
   certified_L1_radius:rho.map(String).join("/"),affine:{constant:String(C),coeffs:G.map(String)}};
}
if(typeof require!=="undefined"&&require.main===module){
 const data=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));
 console.log(JSON.stringify(verifyPSDExclusion(data),null,2));
}
