"use strict";
function replay(){
 const check=(v,msg)=>{if(!v)throw Error(msg)};
 const out={schema:1,graphs:{},marked_rows:0,restriction_scales:0,actual_leaves:0,layer_score_checks:0,posterior_checks:0,walsh_moment_checks:0,predictors:0,pair_covariance_checks:0,dirichlet_checks:0,prediction_bound_checks:0,positive_prediction_bounds:0};
 let seed=0x33d0b48b;const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 const rat=(n,d=1)=>({n:BigInt(n),d:BigInt(d)}),add=(a,b)=>({n:a.n*b.d+b.n*a.d,d:a.d*b.d}),sub=(a,b)=>({n:a.n*b.d-b.n*a.d,d:a.d*b.d}),mul=(a,b)=>({n:a.n*b.n,d:a.d*b.d}),le=(a,b)=>a.n*b.d<=b.n*a.d;
 function scan(n,a){let N=1<<n,e=0,z=0,f=0;for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))e+=a[i*N+x];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){let s=a[i*N+x]+a[i*N+(x^(1<<j))]+a[j*N+x]+a[j*N+(x^(1<<i))];z+=+(s===0);f+=+(s===4)}return {e,z,f,E:n*N/2,F:n*(n-1)*N/8}}
 function graphs(n){let N=1<<n,es=[];for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))es.push([i,x]);let gs=[];if(n===3){for(let mask=0;mask<2**es.length;mask++){let a=new Uint8Array(n*N);for(let t=0;t<es.length;t++)if(mask&(1<<t)){let [i,x]=es[t];a[i*N+x]=a[i*N+(x^(1<<i))]=1}if(!scan(n,a).f)gs.push(a)}}else for(let t=0;t<48;t++){let a=new Uint8Array(n*N),ord=es.slice();for(let j=ord.length-1;j>0;j--){let k=rng()%(j+1);[ord[j],ord[k]]=[ord[k],ord[j]]}for(let [i,x] of ord){if(t%3===0&&rng()%4===0)continue;a[i*N+x]=a[i*N+(x^(1<<i))]=1;if(scan(n,a).f)a[i*N+x]=a[i*N+(x^(1<<i))]=0}gs.push(a)}return gs}
 for(let n=3;n<=5;n++){
  let gs=graphs(n),N=1<<n,r=n-1,W=1<<r;out.graphs[n]=gs.length;
  for(let a of gs)for(let i=0;i<n;i++){
   out.marked_rows++;let axes=Array.from({length:n},(_,j)=>j).filter(j=>j!==i),embed=(x,ax)=>ax.reduce((v,j,k)=>v|((x>>k&1)<<j),0);
   let f=Array.from({length:W},(_,x)=>a[i*N+embed(x,axes)]),row=f.reduce((s,v)=>s+v,0);
   let coef=Array.from({length:W},(_,s)=>f.reduce((v,b,x)=>v+(pop(s&x)%2?-b:b),0));
   let preds=n===3?Array.from({length:1<<W},(_,z)=>z):[0,(1<<W)-1,f.reduce((v,b,x)=>v|(b<<x),0),...Array.from({length:13},()=>rng()&((1<<W)-1))];
   // Direct physical scores on both full data layers.
   let full=[0,1].map(b=>{let g=new Uint8Array(r*W);for(let x=0;x<W;x++)for(let j=0;j<r;j++)g[j*W+x]=a[axes[j]*N+(embed(x,axes)|(b<<i))];return scan(r,g)});
   for(let m=2;m<=r;m++){
    out.restriction_scales++;let M=1<<m,J=Array.from({length:W},(_,s)=>s).filter(s=>pop(s)===m),C=J.length,leaves=[],sumG2=0,eSum=0,zSum=0;
    for(let mask of J){
     let free=Array.from({length:r},(_,j)=>j).filter(j=>mask>>j&1),fixed=(W-1)^mask;
     for(let base=0;base<W;base++)if((base&mask)===0){
      let xs=Array.from({length:M},(_,v)=>base|embed(v,free)),g=xs.reduce((s,x)=>s+f[x],0);
      let layers=[0,1].map(b=>{let h=new Uint8Array(m*M);for(let x=0;x<M;x++)for(let j=0;j<m;j++)h[j*M+x]=a[axes[free[j]]*N+(embed(xs[x],axes)|(b<<i))];return scan(m,h)});
      check(layers.every(s=>s.f===0),"layer square-free");eSum+=layers[0].e+layers[1].e;zSum+=layers[0].z+layers[1].z;sumG2+=g*g;leaves.push({xs,g,layers});out.actual_leaves++;
     }
    }
    let L=rat(3,4),E=m*M/2,F=m*(m-1)*M/8;
    check(eSum*full[0].E===(full[0].e+full[1].e)*E*leaves.length,"exact mean data density");
    check(zSum*full[0].F===(full[0].z+full[1].z)*F*leaves.length,"exact mean data vacancy");out.layer_score_checks+=2;
    let moment=coef.reduce((v,h,s)=>v+h*h*J.filter(j=>!(j&s)).length,0);
    check(sumG2*W===moment*M,"Walsh conditional second moment");out.walsh_moment_checks++;
    let gMean=rat(row,W),beta=rat(1,5),one=rat(1),c=rat(4*5*(m-1)+5-2*m,4*5*(m-1)),inv=rat(c.d,c.n),caps=[];
    for(let price of [rat(0),rat(1,2),rat(2)]){
     let aMean=sub(L,sub(rat(eSum,2*E*leaves.length),mul(price,rat(zSum,2*F*leaves.length))));
     check(le(rat(0),aMean),"mean deficit");
     for(let l of leaves){let q=rat(l.g,M),d=sub(L,sub(rat(l.layers[0].e+l.layers[1].e,2*E),mul(price,rat(l.layers[0].z+l.layers[1].z,2*F))));check(le(q,add(sub(one,beta),mul(d,inv))),"posterior cap");out.posterior_checks++}
     check(le(rat(sumG2,W*M*C),add(mul(sub(one,beta),gMean),mul(aMean,inv))),"second moment cap");out.posterior_checks++;
     caps.push(mul(aMean,inv));
    }
    for(let pred of preds){
     out.predictors++;let z=Array.from({length:W},(_,x)=>pred>>x&1),zsum=z.reduce((s,b)=>s+b,0),tp=z.reduce((s,b,x)=>s+b*f[x],0),I=0,cross=0,pairs=0;
     for(let x=0;x<W;x++)for(let j=0;j<r;j++)I+=+(z[x]!==z[x^(1<<j)]);
     for(let l of leaves){let h=l.xs.reduce((s,x)=>s+z[x],0);cross+=l.g*h;pairs+=h*(M-h)}
     check(tp*M*C-cross<=pairs,"covariance resampling identity bound");out.pair_covariance_checks++;
     check(4*r*pairs<=m*I*M*C,"Dirichlet resampling bound");out.dirichlet_checks++;
     for(let cap of caps){let margin=sub(sub(mul(beta,gMean),cap),rat(m*I,4*r*W)),err=rat(row+zsum-2*tp,W);check(le(margin,mul(sub(one,beta),err)),"prediction inequality");out.prediction_bound_checks++;if(margin.n>0n)out.positive_prediction_bounds++}
    }
   }
  }
 }
 return out
}
console.log(JSON.stringify(replay()));
