export function modularCandidates(word, model, minPrime=50000, limit=400000) {
  const k=model.lengths.length, degree=model.f.length-1;
  const mod=(a,p)=>((a%p)+p)%p;
  function prime(p){if(p%2===0)return false;for(let z=3;z*z<=p;z+=2)if(p%z===0)return false;return true}
  function pow(a,e,p){let b=1;for(;e;e=Math.floor(e/2),a=a*a%p)if(e%2)b=b*a%p;return b}
  function val(x,p){const [a,b="1"]=String(x).split("/");if(+b%p===0)throw Error("denominator zero");return mod(+a*pow(+b,p-2,p),p)}
  function evalAt(cs,t,p){let a=0;for(let i=cs.length-1;i>=0;i--)a=(a*t+cs[i])%p;return a}
  const tri=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let h=j+1;h<10;h++)tri.push([i,j,h]);
  const matrix=Array.from({length:10},()=>Array(10).fill(-1));let edge=0;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)matrix[i][j]=matrix[j][i]=word[edge++];
  let p=minPrime|1, roots=[];
  for(;p<limit;p+=2){
    if(!prime(p))continue;let f=model.f.map(q=>val(q,p));roots=[];
    for(let t=0;t<p;t++)if(evalAt(f,t,p)===0)roots.push(t);
    if(roots.length===degree)break;
  }
  if(p>=limit)throw Error("no splitting prime");
  const branches=[];
  for(const root of roots){
    const old=model.lengths.map(q=>evalAt((Array.isArray(q)?q:[q]).map(e=>val(e,p)),root,p));
    if(new Set(old).size!==k||old.includes(0))throw Error("palette collapsed");
    const oldSet=new Set(old),d=matrix.map(row=>row.map(j=>j<0?0:old[j]));
    const points=new Map(),zeroGrams=[];let tested=0,live=0,oldSiteAs=0;
    const oldRows=new Map(d.map((r,i)=>[r.join(","),i]));let zeroForeign=0;
    const maxFresh=8-k; const decisions=[]; let decisionCode=0;
    function candidate(tr,a,b,c,u,v,Hinv){const [i,j,h]=tr,U=mod(a+b-c,p);
      const x=mod((2*b*mod(a+u,p)-U*mod(b+v,p)),p)*Hinv%p;
      const y=mod((2*a*mod(b+v,p)-U*mod(a+u,p)),p)*Hinv%p;
      const z=mod(1-x-y,p),spread=mod((z*x%p)*a+(z*y%p)*b+(x*y%p)*c,p);
      let radii=[],fs=new Set;tested++;if(decisionCode%(1+k**3)){const r0=old[Math.floor((decisionCode%(1+k**3)-1)/k**2)],d0=mod(x*a+y*b-spread,p);if(r0!==d0)return;}
      for(let t=0;t<10;t++){let r=mod(z*d[i][t]+x*d[j][t]+y*d[h][t]-spread,p);radii.push(r);
        if(!oldSet.has(r)){fs.add(r);if(fs.size>maxFresh)return}}
      live++;
      const key=radii.join(",");if(oldRows.has(key)){oldSiteAs++;decisions.push([decisionCode,oldRows.get(key)]);return}
      if(radii.includes(0))zeroForeign++;
      if(!points.has(key))points.set(key,{tr,z,x,y,spread,radii,fresh:[...fs],count:0,decision:decisionCode,id:10+points.size});
      points.get(key).count++;decisions.push([decisionCode,points.get(key).id]);
    }
    for(let m=0;m<tri.length;m++){const tr=tri[m],[i,j,h]=tr,a=d[i][j],b=d[i][h],c=d[j][h],U=mod(a+b-c,p);
      const H=mod(4*a*b-U*U,p);if(!H){zeroGrams.push(m);continue}
      const inv=pow(H,p-2,p);decisionCode=m*(1+k**3);candidate(tr,a,b,c,0,0,inv);for(const r of old)for(const s of old)for(const t of old){decisionCode++;candidate(tr,a,b,c,r-s,r-t,inv)}}
    let rows=[...points.values()],f0=new Map;for(const x of word.map(v=>old[v]))f0.set(x,(f0.get(x)||0)+1);
    const between=(a,b)=>{const [i,j,h]=b.tr;return mod(b.z*a.radii[i]+b.x*a.radii[j]+b.y*a.radii[h]-b.spread,p)};
    const pairs=rows.map(a=>rows.map(b=>between(a,b)));
    const out={};let silly=0,tooFew=0,repFew=0,overBudget=0;let distinctFew=[],repProfiles={};
    for(let i=0;i<rows.length;i++)for(let j=i;j<rows.length;j++)for(let h=j;h<rows.length;h++){
      let f=new Map(f0);for(const ix of [i,j,h])for(const l of rows[ix].radii)f.set(l,(f.get(l)||0)+1);
      for(const l of [pairs[i][j],pairs[i][h],pairs[j][h]])f.set(l,(f.get(l)||0)+1);
      if(f.size>7){overBudget++;continue}
      const rare=[...f.values()].filter(c=>c<=13).length, profile=[...f.values()].sort((a,b)=>a-b).join(",");
      if(i===j||j===h){repProfiles[profile]=(repProfiles[profile]||0)+1;if(rare<3)repFew++;continue}
      out[rare]=(out[rare]||0)+1;if(rare<3){tooFew++;if(distinctFew.length<3)distinctFew.push([i,j,h,profile])}}
    branches.push({root,old,zeroGrams,tested,live,retainedDistinct:rows.length,oldSiteAs,zeroForeign,overBudget,out,tooFew,repFew,repProfileCount:Object.keys(repProfiles).length,distinctFew,
      descriptors:rows.map(r=>[r.tr,r.x,r.y,r.spread,r.radii,r.count,r.decision]),decisions});
  }
  return {prime:p,branches};
}
export function twoPin(m){const p=m.modulus,M=x=>((x%p)+p)%p,pow=(x,n)=>{let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n>>=1}return a},div=(a,b)=>M(a)*pow(M(b),p-2)%p,S=new Map;for(let i=0;i<p;i++)S.set(i*i%p,i);let base=2;while(S.has(base))base++;let inv=pow(base,p-2),add=(a,b)=>[M(a[0]+b[0]),M(a[1]+b[1])],neg=a=>[M(-a[0]),M(-a[1])],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[M(a[0]*b[0]+base*a[1]*b[1]),M(a[0]*b[1]+a[1]*b[0])],scale=(a,k)=>[M(a[0]*k),M(a[1]*k)],row=m.matrix.map(r=>r.map(x=>m.hues[x])),a=row[0][1];let anchor=2,Y;for(;anchor<10;anchor++){let b=row[0][anchor],u=div(a+b-row[1][anchor],2),H=M(a*b-u*u);if(H){Y=[b,u,H];break}}let[b,u,H]=Y,sites=row.slice(0,10).map(r=>{let s=div(a+r[0]-r[1],2),t=div(b+r[0]-r[anchor],2);return [div(b*s-u*t,H),div(a*t-u*s,H)]});let result=new Map,checks=0;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){let [x,y]=sites[i],dx=M(sites[j][0]-x),dy=M(sites[j][1]-y),vx=M(-u*dx-b*dy),vy=M(a*dx+u*dy),e=row[i][j];for(let r of m.old.map(h=>m.hues[h]))for(let s of m.old.map(h=>m.hues[h])){let t=div(r-s+e,2*e),w2=div(div(r,e)-t*t,H),v=S.has(w2)?[S.get(w2),0]:[0,S.get(w2*inv%p)];for(let v1 of [v,neg(v)]){checks++;let X=add([M(x+t*dx),0],scale(v1,vx)),Y=add([M(y+t*dy),0],scale(v1,vy));let R=sites.map(([xx,yy])=>{let q=sub(X,[xx,0]),z=sub(Y,[yy,0]);return add(add(scale(mul(q,q),a),scale(mul(q,z),2*u)),scale(mul(z,z),b))});let old=m.old.map(i=>m.hues[i]+",0");if(new Set([...old,...R.map(String)]).size>8)continue;result.set(X+";"+Y,{point:[X,Y],row:R,anchors:[i,j,r,s]});}}}return {prime:p,quadratic_nonresidue:base,anchor,checks,oldRows:sites,points:[...result.values()]}}
