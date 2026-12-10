"use strict";
function replay(){
 const out={schema:1,graphs:{},row_masks:0,label_assignments:0,literal_repairs:0,pointwise_wedge_bounds:0,optimal_degree_checks:0,price_gap_checks:0,exact_small_price_checks:0,strict_reduced_gaps:0,strict_fair_gaps:0};const ck=(b,s)=>{if(!b)throw Error(s)};const pc=x=>{let s=0;while(x){x&=x-1;s++}return s};let seed=19237;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 for(let n=2;n<=4;n++){
 const N=1<<n,m=n-1,E=[],idx=new Map(),F=[];
 for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){idx.set(x*n+j,E.length);E.push([x,j])}
 const eid=(x,j)=>idx.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
 for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
 const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
 if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<16;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rnd()%5!==0))g|=bit(e);gs.push(g)}
 out.graphs[n]=gs.length;
 for(const g of gs)for(let i=0;i<n;i++){
 const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),row=sites.map(x=>eid(x,i)),rm=row.reduce((s,e)=>s|bit(e),0n),L=[],Z=[],copy=new Map(),vul=[];
 for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){const a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){let l=L.length;L.push({u,v,a,b});copy.set(a,[l,0]);copy.set(b,[l,1])}else if(!has(g,a)&&!has(g,b))Z.push([u,v])}
 let oldHorizontal=0;for(const f of F)if(f.j!==i&&f.k!==i){const a=f.e.map((e,k)=>[e,k]).filter(([e])=>has(g,e));if(!a.length)oldHorizontal++;else if(a.every(([e])=>copy.has(e))){const p=a.map(([e])=>copy.get(e));let kind=a.length===1?"s":a.length===2&&(a[0][1]>>1)===(a[1][1]>>1)?"o":a.length===2?"a":"t";vul.push({p,kind})}}
 const prices=[0,1,2,4,8,16],den=2*m,records=[];
 for(let T=0;T<1<<K;T++){
 const inT=u=>!!(T>>u&1),D=L.map((_,j)=>j).filter(j=>inT(L[j].u)&&inT(L[j].v)),ds=new Map(D.map((l,j)=>[l,j])),deg=Array(K).fill(0),zdeg=Array(K).fill(0);
 for(const l of D){deg[L[l].u]++;deg[L[l].v]++}let z=0;for(const [u,v] of Z){if(!inT(u)&&!inT(v))z++;if(inT(u)&&!inT(v))zdeg[u]++;if(inT(v)&&!inT(u))zdeg[v]++}
 const W=deg.reduce((s,d)=>s+d*(d-1)/2,0),maxdeg=Math.max(...deg),active=vul.filter(f=>f.p.every(([l])=>ds.has(l))),S=active.filter(f=>f.kind==="s").length,A=active.filter(f=>f.kind==="a").length;
 let hmin=Infinity,rmin=Infinity;
 for(let mask=0;mask<1<<D.length;mask++){
 let h=0,r=0;for(const f of active)if(f.p.every(([l,b])=>(mask>>ds.get(l)&1)===b)){h++;if(f.kind==="s"||f.kind==="o")r++}
 ck(r<=h&&h-r<=2*W,"pointwise wedge bound");out.pointwise_wedge_bounds++;out.label_assignments++;hmin=Math.min(hmin,h);rmin=Math.min(rmin,r);
 if(n<=3||mask===0||mask===(1<<D.length)-1){let q=g&~rm;for(let u=0;u<K;u++)if(inT(u))q|=bit(row[u]);for(let j=0;j<D.length;j++){let l=L[D[j]];q&=~bit(mask>>j&1?l.b:l.a)}ck(valid(q),"literal square exclusion");ck(fm.filter(f=>(q&f)===0n).length===oldHorizontal+z+h,"literal vacancy identity");out.literal_repairs++}
 }
 ck(hmin>=rmin&&hmin-rmin<=2*W,"minimized bound");ck(A<=2*W,"adjacent count");out.row_masks++;records.push({T,D:D.length,z,hmin,rmin,S,A,W,maxdeg,deg,zdeg,base:K-pc(T)+D.length});
 }
 for(const num of prices){
 const r=Math.floor((den+num*m)/(den+num)),scores=[a=>den*a.base+num*(a.z+a.hmin),a=>den*a.base+num*(a.z+a.rmin),a=>4*den*a.base+num*(4*a.z+2*a.S+a.A),a=>4*den*a.base+num*(4*a.z+2*a.S)];
 const best=scores.map(f=>Math.min(...records.map(f)));
 for(let k=0;k<scores.length;k++)for(const a of records)if(scores[k](a)===best[k]){ck(a.maxdeg<=r,"optimal conflict degree");for(let u=0;u<K;u++)if(a.T>>u&1)ck(den*(a.deg[u]-1)<=num*a.zdeg[u],"optimal local degree");out.optimal_degree_checks++}
 ck(best[0]>=best[1]&&best[0]-best[1]<=num*r*(r-1)*K,"unrestricted gap");ck(best[2]>=best[3]&&best[2]-best[3]<=num*r*(r-1)*K,"fair phase gap");out.price_gap_checks+=2;
 if(r<=1){ck(best[0]===best[1]&&best[2]===best[3],"matching exactness");out.exact_small_price_checks+=2}
 if(best[0]>best[1])out.strict_reduced_gaps++;if(best[2]>best[3])out.strict_fair_gaps++;
 }
 }
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
