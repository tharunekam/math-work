const {descriptors,pairOptions}=require('./pair.js');

function allProfiles(rows,visit){
 const cache=new Map;
 function possible(i,n,u,g,s,b){
  if(!n)return !(u||g||s||b); if(i<0||u>n||g>4*n||s>6*n||b>6*n||b<3*n)return false;
  const key=(((((i*19+n)*6+u)*13+g)*7+s)*81+b);if(cache.has(key))return cache.get(key);
  let answer=false;const z=rows[i];for(let j=0;j<=n;j++){if(j*z.u>u||j*z.g>g||j*z.s>s||j*z.b>b)break;
    if(possible(i-1,n-j,u-j*z.u,g-j*z.g,s-j*z.s,b-j*z.b)){answer=true;break;}}
  cache.set(key,answer);return answer;
 }
 const ids=[],ns=[];
 function walk(i,n,u,g,s,b){
  if(!n){visit(ids,ns);return;}
  const z=rows[i];
  for(let j=0;j<=n;j++){if(j*z.u>u||j*z.g>g||j*z.s>s||j*z.b>b)break;
   if(!possible(i-1,n-j,u-j*z.u,g-j*z.g,s-j*z.s,b-j*z.b))continue;
   if(j){ids.push(i);ns.push(j);}walk(i-1,n-j,u-j*z.u,g-j*z.g,s-j*z.s,b-j*z.b);if(j){ids.pop();ns.pop();}
  }
 }
 walk(rows.length-1,18,5,12,6,80);
}
function projections(base,prices,prior){
 const r=descriptors(),N=r.length,L=prices.length;
 const target=r.map(z=>[z.d,z.inn,z.t,6*z.t,5*(z.inn-z.t),2*z.h,9+14*z.s,2*z.p]);
 const lo=[],hi=[],th=[];
 for(let i=0;i<N;i++){
  const mn=new Int16Array(N*L),mx=new Int16Array(N*L),rt=[];
  for(let j=0;j<N;j++){
   const opt=pairOptions(r[i],r[j]);
   for(let t=0;t<L;t++){
    const p=prices[t],obj=p.map((v,k)=>[v,k]).filter(y=>y[0]),idx=t*N+j;
    mn[idx]=32000;mx[idx]=-32000;
    for(const z of opt){let x=0;for(const [w,k] of obj)x+=w*z[k];mn[idx]=Math.min(mn[idx],x);mx[idx]=Math.max(mx[idx],x);}
   }
  }
  for(const p of prices)rt.push(p.reduce((z,w,k)=>z+w*target[i][k],0));lo.push(mn);hi.push(mx);th.push(rt);
 }
 const out=[],checks=Array(L).fill(0),minGood=18;let count=0;
 function visit(ids,ns){
  count++;
  for(let k=0;k<ids.length;k++){const i=ids[k],rt=th[i],mn=lo[i],mx=hi[i];
   for(let j=0;j<L;j++){let a=0,b=0,base=j*N;for(let l=0;l<ids.length;l++){const m=ns[l]-Number(l===k);a+=mn[base+ids[l]]*m;b+=mx[base+ids[l]]*m;}
    if(rt[j]<a||rt[j]>b){checks[j]++;return;}
   }
  }
  out.push(ids.map((v,k)=>2**7*ns[k]+v));
 }
 if(prior)for(const row of prior)visit(row.map(x=>x%128),row.map(x=>x>>7));else allProfiles(r,visit);
 return {count,checks,out};
}

module.exports={allProfiles,projections};
