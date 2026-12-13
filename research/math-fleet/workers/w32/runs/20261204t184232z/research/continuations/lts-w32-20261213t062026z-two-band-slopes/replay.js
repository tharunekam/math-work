"use strict";
const replay = function replay(){
 const ck=(b,s)=>{if(!b)throw Error(s)};
 const g=[-1504408n,0n]; // actual angle assembled independently below
 const gm=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
 let a=[1n,0n];for(const [x,y] of [[22n,23n],[28n,15n],[10n,3n],[10n,1n],[3n,2n],[2n,1n]])a=gm(a,[x,y]);
 const b=[a[0],-a[1]],N=x=>x[0]**2n+x[1]**2n;
 const ip=(x,y)=>x[0]*y[0]+x[1]*y[1];
 const gcd=(x,y)=>{if(x<0n)x=-x;if(y<0n)y=-y;while(y!==0n){let z=x%y;x=y;y=z;}return x};
 const pnorm=N(a);
 function rows(){
  const out=[];
  for(let d=1;d<=6;d++){
   const M=2*d+1,D=3*d+1;
   let bp=[1n,0n];const bpows=[bp];for(let j=1;j<=D;j++){bp=gm(bp,b);bpows.push(bp)}
   function evalHorner(c){let w=[0n,0n];for(let j=D;j>=0;j--){const v=gm(w,a);const s=c[j]||0n;const t=bpows[D-j];w=[v[0]+s*t[0],v[1]+s*t[1]];}return w}
   for(const [mode,t,control] of [["common",1,false],["mixed",1,false],["fan",1,false],["fan",1,true],["fan",2,false],["fan",2,true]]){
    let H=[ [1n] ];for(let i=2;i<=d+1;i++){let h=[];for(let flag=0;flag<2;flag++)for(let c of H){let z=Array(c.length+1).fill(0n);for(let j=0;j<c.length;j++){z[j]+=c[j]*BigInt(flag?i:1);z[j+1]+=c[j]*BigInt(flag?(control?-1:1):i)}h.push(z)}H=h}
    let A=[],B=[];function add(out,p,s){let c=Array(D+1).fill(0n);for(let j=0;j<p.length;j++){c[j]=p[j];c[j+M]=p[j]*BigInt(s)}out.push({v:evalHorner(c),s})}
    if(mode==="fan"){
     let c=H.reduce((m,z)=>{let s=z.reduce((t,x)=>t+(x<0n?-x:x),0n);return s>m?s:m},0n)+1n;
     for(let j=1;j<=t;j++){let k=4n*c*BigInt(j);add(A,[k],1);add(B,[k],2);for(let z of H){let w=z.slice();w[0]+=k;add(A,w,2);add(B,w,1)}}
    }else for(let i=0;i<H.length;i++){let s=mode==="common"?1:1+i%2;add(A,H[i],s);add(B,H[i].map(x=>-x),s)}
    const n=A.length;ck(new Set([...A,...B].map(x=>x.v.join(":"))).size===2*n,"disjoint");
    let all=new Set(),g0=0n,rad=0n,min=Array(6).fill(Infinity),max=Array(6).fill(0);
    const ps=[5n,13n,101n,109n,1009n,1013n];
    for(let x of [...A,...B]){let z=N(x.v);if(z>rad)rad=z}
    let peakA=0,peakB=0,unequalPeak=0,fanA=0,fanB=0;
    for(const [side,other,which] of [[A,B,0],[B,A,1]])for(let x of side){
     const L=[],C=[];for(let y of other){let v=N([x.v[0]-y.v[0],x.v[1]-y.v[1]]);L.push(v);if(x.s!==y.s)C.push(v);
      if(which===0){all.add(v);g0=gcd(g0,v);for(let j=0;j<ps.length;j++){let u=v,k=0;while(u%ps[j]===0n){u/=ps[j];k++}min[j]=Math.min(min[j],k);max[j]=Math.max(max[j],k)}}
     }
     function freq(z){z.sort((x,y)=>x<y?-1:x>y?1:0);let p=0,c=0,last=null;for(let v of z){c=last===v?c+1:1;if(c>p)p=c;last=v}return p}
     const f=freq(L);unequalPeak=Math.max(unequalPeak,freq(C));
     if(which===0){peakA=Math.max(peakA,f);fanA+=Number(f>=2**d)}else{peakB=Math.max(peakB,f);fanB+=Number(f>=2**d)}
    }
    ck(unequalPeak<=4,"unequal peak");out.push({d,t,mode,control,n,palette:all.size,edges:n*n,max_pinned_A:peakA,max_pinned_B:peakB,max_unequal_fiber:unequalPeak,pins_with_fiber_at_least_h_A:fanA,pins_with_fiber_at_least_h_B:fanB,spectrum_gcd:g0.toString(),radius_squared:rad.toString(),nominal_period: (pnorm**BigInt(D)).toString(),raw_subperiod:rad<(pnorm**BigInt(D))**2n,selected_prime_min_valuations:min,selected_prime_max_valuations:max});
   }
  }return out
 }
 // Four actual distinct target slopes and complete 4+4 cross-palette.
 const c=[a[0],-a[1]];
 // z^M with M=3; scale all points by c^3.
 const pow=(x,k)=>{let w=[1n,0n];while(k-->0)w=gm(w,x);return w};
 const aa=pow(a,3),bb=pow(c,3);
 const pt=(x,y)=>[x*bb[0]+y*aa[0],x*bb[1]+y*aa[1]];
 const X=[[10n,20n],[40n,40n],[50n,100n],[60n,120n]].map(([x,y])=>pt(x,y));
 const Y=[[9n,17n],[11n,23n],[7n,19n],[13n,21n]].map(([x,y])=>pt(x,y));
 const sharp=Y.map(y=>N([X[0][0]-y[0],X[0][1]-y[1]]));ck(new Set(sharp).size===1,"sharp fiber");
 ck(new Set([...X,...Y].map(x=>x.join(","))).size===8,"sharp disjoint");
 let palette=new Set();for(let x of X)for(let y of Y)palette.add(N([x[0]-y[0],x[1]-y[1]]));
 return {classification:"RESEARCH_ONLY",gaussian_angle:a.map(String),rows:rows(),sharp:{n:4,palette:palette.size,complete_edges:16,sharp_fiber:4,actual_squared_label:sharp[0].toString(),target_slopes:["17/9","23/11","19/7","21/13"]}};
};
console.log(JSON.stringify(replay(),null,2));
