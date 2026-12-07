import {factor,split} from './orbit-sieve.mjs';
export function classifyShort(rows,M,H,phiCut,maxRepeat){
 const md=(a,n)=>(a%n+n)%n,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const valid=[];for(let n=2;n<=Math.floor(phiCut*77/16);n++){if(M%n===0)continue;const ff=factor(n),rad=ff.reduce((a,[p])=>a*p,1),phi=ff.reduce((a,[p])=>a/p*(p-1),n);if(ff.some(([p])=>p>23)||n/rad>maxRepeat||phi>phiCut)continue;valid.push(n);}
 const table=rows.map(row=>({...row,tested:0,passed:[]}));
 for(const n of valid){const L=n/gcd(M,n)*M,step=L/n,unit=L/M,fs=[split(L,0),split(L,1)];
  for(const row of table){
   const params=fs.map(({ell,W,pow})=>{const point=(site,k)=>md(site.reduce((z,h)=>z+W[md(h*k,M)*unit],0),ell);
    const t=row.refs.map(j=>md(point(row.points[j],1)-point(row.points[row.pin],1),ell));
    const conj=row.refs.map(j=>md(point(row.points[j],-1)-point(row.points[row.pin],-1),ell));
    return {ell,W,pow,t,conj};});
   for(let j=1;j<n;j++){if(gcd(j,n)!==1)continue;const e=j*step;
    if(row.dirs.some(h=>6*Math.min(md(e-h*unit,L),md(h*unit-e,L))>=L))continue;row.tested++;
    let any=false;
    for(let typ=0;typ<3;typ++){let both=true;for(const {ell,W,pow,t,conj}of params){
     const fg=h=>{const X=W[md(h*e,L)];if(typ<2)return [X*md(X-t[typ],ell)%ell,md(1-conj[typ]*X,ell)];
      return [md(X-t[0],ell)*md(1-conj[1]*X,ell)%ell,md(1-conj[0]*X,ell)*md(X-t[1],ell)%ell];};
     const [u,v]=fg(1);if(pow(u,L)!==pow(v,L)){both=false;break;}
     for(const h of H){if(gcd(L,h)!==1)throw Error('not Galois');
      const [u1,v1]=fg(h);if(u1*pow(v,h)%ell!==v1*pow(u,h)%ell){both=false;break;}}
     if(!both)break;}
     if(both){any=true;break;}
    }
    if(any)row.passed.push([j,n]);}
  }
 }
 return {orders:valid,table};
}

export function exceptionalPins(){
 const fixed=[[2,-4],[3,-4],[4,-2],[4,-3]];
 return fixed.map(([b,q])=>({b,q,points:[[],[0],[b],[0,(q+45)%30]],pin:2,refs:[1,3],dirs:[(b+15)%30]}));
}
export function innerCandidates(G,row,siteIndex,scaleFrom,external){
 const step=60/scaleFrom,sites=row.points.map(v=>v.reduce((a,h)=>G.plus(a,G.w[(h*step)%60]),G.z)),allowed=[];
 for(let j=0;j<60;j++){
  if(external&&j%step&&!external.some(([u,n])=>60*u===j*n))continue;
  const y=G.plus(sites[siteIndex],G.w[j]);if(sites.some(t=>G.key(t)===G.key(y)))continue;
  const T=[...sites,y],edges=G.edges(T);
  if(G.valid(T)&&!edges.some((r,k)=>r.some(u=>edges[u].some(w=>k!==w&&r.includes(w)))))allowed.push(j);
 }return allowed;
}
