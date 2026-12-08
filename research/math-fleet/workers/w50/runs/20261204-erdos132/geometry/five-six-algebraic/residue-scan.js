'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const phase=(m)=>m===0?[[0,0],[1,0],[-1,0],[0,1],[0,-1]]:[[0,0],[-1,0],[1,0],[-1,1],[0,1]];
function records(model){
 const pins=phase(model),H=[],axes=[];
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  const e=pins[i].map((v,k)=>v+pins[j][k]);if(!axes.some(h=>''+h===''+e))axes.push(e);
  let [a,b]=pins[i].map((v,k)=>v-pins[j][k]);if(a<0||(!a&&b<0)){a=-a;b=-b;}if(!H.some(h=>''+h===a+','+b))H.push([a,b]);
 }
 const groups=axes.map(e=>{const v=[];for(let i=0;i<5;i++)if(!v.some(j=>pins[i].every((c,k)=>c+pins[j][k]===e[k])))v.push(i);return v;});
 const words=[];
 for(let i=0;i<3;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<5;k++)for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)if(a!==b&&b!==c&&a!==c)words.push([0,i,j,k,a,b,c]);
 for(let g=0;g<axes.length;g++){const s=groups[g];if(s.length<4)continue;for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let a=0;a<6;a++)for(let b=0;b<6;b++)if(a!==b)words.push([1,g,i,j,a,b]);}
 return {pins,H,axes,groups,words};
}
function population(K,model,u,f,ids,B){
 const {P}=K,N=BigInt(P)**BigInt(f.length-1)-1n,M=(a,b)=>K.rem(K.mul(a,b),f),sub=(a,b)=>K.add(a,b,-1),add=K.add;
 const power=(a,n)=>K.power(a,((BigInt(n)%N)+N)%N,f),v=K.rem([0,1],f),cache=new Map();
 function char(i,j){const key=i+','+j;if(!cache.has(key))cache.set(key,M(power([u],i),power(v,j)));return cache.get(key);}
 const Z=B.pins.map(([i,j])=>char(i,j)),C=B.pins.map(([i,j])=>char(-i,-j)),D=B.H.map(([i,j])=>sub(sub([2],char(i,j)),char(-i,-j))),points=Z.map((p,i)=>[p,C[i]]);
 let wild=0;
 for(const id of ids){const w=B.words[id];let X,Y,h;
  if(w[0]===0){const [,i,j,k,a,b,c]=w,T=sub(C[j],C[i]),U=sub(Z[j],Z[i]),V=sub(C[k],C[i]),W=sub(Z[k],Z[i]),E=sub(D[a],D[b]),F=sub(D[a],D[c]);
   h=sub(M(T,W),M(U,V));X=sub(M(E,W),M(U,F));Y=sub(M(T,F),M(V,E));
  }else{const [,g,i,j,a,b]=w,t=char(...B.axes[g]),lev=l=>{const n=B.groups[g][l];return add(Z[n],M(t,C[n]));};h=sub(lev(j),lev(i));Y=sub(D[a],D[b]);X=M(t,Y);}
  if(!h.length){wild++;continue;}const hi=power(h,-1);points.push([M(X,hi),M(Y,hi)]);
 }
 const key=(a,b)=>M(sub(a[0],b[0]),sub(a[1],b[1])).join(','),E=points.map((p,i)=>points.slice(0,i).map(q=>key(p,q))),base=new Set(E.slice(0,5).flat());
 const weak=model===0?2:6,needed=17-weak-wild;let upper=5;
 function search(used,start,palette){upper=Math.max(upper,used.length);if(upper>=needed)return;
  for(let j=start;j<points.length;j++){if(used.length+points.length-j<=upper||upper>=needed)return;const q=new Set(palette);for(const k of used)q.add(E[j][k]);if(q.size<=8)search([...used,j],j+1,q);}
 }
 search([0,1,2,3,4],5,base);return {qualified:ids.size,wild,upper:upper+weak+wild};
}
function scan(model,data,p,u,B=records(model)){
 const K=primeAlgebra(p),threshold=model===0?10:6,all=data.factors,up=[1],entries=new Map(),global=new Set(),infty=new Set(),zero=new Set(),factCache=new Map();
 const attach=(S,ids)=>{for(const v of ids)S.add(v);};
 for(const row of all){const coeff=[];let deg=0;for(const [i,j,c] of row.poly){while(up.length<=i)up.push(up.at(-1)*u%p);coeff[j]=K.red((coeff[j]||0)+up[i]*Number(c));deg=Math.max(deg,j);}
  for(let i=0;i<coeff.length;i++)coeff[i]??=0;K.trim(coeff);
  if(!coeff.length){attach(global,row.ids);continue;}
  if(coeff.length<=deg)attach(infty,row.ids);if(!coeff[0])attach(zero,row.ids);
  const h=K.monic(coeff),key=h.join(',');if(!factCache.has(key))factCache.set(key,K.factor(h));
  for(const g of factCache.get(key)){if(g.length===2&&!g[0])continue;const k=g.join(',');if(!entries.has(k))entries.set(k,new Set());attach(entries.get(k),row.ids);}
 }
 for(const s of [zero,infty])attach(s,global);
 if(global.size>=threshold||zero.size>=threshold||infty.size>=threshold)return {u,wild:global.size,zero:zero.size,infty:infty.size,possible:true};
 let maximum=5,qualified=0;
 for(const [key,s] of entries){attach(s,global);if(s.size<threshold)continue;qualified++;
  const r=population(K,model,u,key.split(',').map(Number),s,B);maximum=Math.max(maximum,r.upper);if(maximum>=17)return {u,possible:true,qualified,maximum,factor:key};}
 return {u,possible:false,qualified,maximum};
}
module.exports={records,scan,population};
if(require.main===module){const fs=require('fs'),[m,p,first,last,out]=process.argv.slice(2),model=Number(m),data=require('./factors-'+model+'.json'),B=records(model),rows=[];
 for(let u=Number(first);u<Number(last);u++)rows.push(scan(model,data,Number(p),u,B));
 fs.writeFileSync(out,JSON.stringify({model,prime:Number(p),rows})+'\n');}
