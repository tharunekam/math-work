'use strict';
function twoHighPentagons(K){
 const {C,Z,X,Y,k,plus,minus,times,conj}=K,S=C(10),p=X.map((x,i)=>[times(S,x),times(S,Y[i])]),high=[ [[-14n,-8n],[-2n,6n]], [[-6n,8n],[6n,2n]] ];
 const dot=(p,q)=>plus(times(p[0],q[0]),times(k,times(p[1],q[1]))),sub=(p,q)=>p.map((x,i)=>minus(x,q[i])),dist=(p,q)=>dot(sub(p,q),sub(p,q)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 for(const [j,w] of high.entries()){const sign=j?-1n:1n,d5=[1n,2n],radius=plus(C(280),times(C(40n*sign),d5)),spoke=plus(C(1080),times(C(200n*sign),d5));if(!eq(dot(w,w),radius)||!eq(dist(w,p[0]),spoke))throw Error('moment seed mismatch');}
 const H=[];for(const q of [dist(p[0],p[1]),dist(p[0],p[2]),...high.flatMap(w=>p.map(v=>dist(w,v)))])if(!H.some(z=>eq(z,q)))H.push(q);if(H.length!==8)throw Error('expected eight values');
 const P=p[0],ab=sub(p[1],P),ac=sub(p[2],P),A=times(C(2),ab[0]),B=times(C(2),times(k,ab[1])),D=times(C(2),times(k,ac[1])),C1=times(C(2),ac[0]),det=minus(times(A,D),times(B,C1)),inv=conj(det),den=times(det,inv);if(den[1]||!den[0])throw Error('invalid denominator');
 const den2=times(den,den),HH=H.map(q=>times(q,den2)),pins=p.map(q=>q.map(x=>times(x,den))),sites=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let l=0;l<8;l++){const u=minus(H[i],H[j]),v=minus(H[i],H[l]),w=[times(inv,minus(times(D,u),times(B,v))),times(inv,minus(times(A,v),times(C1,u)))];if(!eq(dist(w,pins[0]),HH[i])||!pins.every(t=>HH.some(h=>eq(h,dist(w,t)))))continue;sites.push(w);}
 const ok=sites.map((v,i)=>sites.map((w,j)=>i!==j&&HH.some(h=>eq(h,dist(v,w)))));let best=0;function visit(n,p){best=Math.max(best,n);for(let i=0;i<p.length&&n+p.length-i>best;i++)visit(n+1,p.slice(i+1).filter(j=>ok[p[i]][j]));}visit(0,sites.map((_,i)=>i));return {distinctPalette:H.map(q=>q.map(String)),extraCandidates:sites.length,maximum:5+best};
}
module.exports={twoHighPentagons};
if(require.main===module)console.log(JSON.stringify(twoHighPentagons(require('./scaled-kernel.js').scaledPentagonKernel())));
