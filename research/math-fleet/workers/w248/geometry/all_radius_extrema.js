function all_radius_extrema(maxRadius=100){
 const I=[1n,0n,0n,1n],A=[3n,1n,1n,0n],D=[2n,1n,1n,0n],E=[4n,1n,1n,0n];
 const tr=x=>x[0]+x[3],mul=([a,b,c,d],[p,q,r,s])=>[a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s],power=(x,k)=>Array.from({length:k}).reduce(y=>mul(y,x),I);
 const canon=x=>x.find(v=>v!==0n)>0n?x:x.map(a=>-a),inv=([a,b,c,d])=>[d,-b,-c,a];
 const C=a=>[BigInt(a),1n,1n,0n],key=x=>canon(x).join(','),digitCircle=d=>d.map((_,i)=>d.slice(i).concat(d.slice(0,i)).join(',')).sort()[0];
 function winners(r){const k=Math.floor(r/4),a=x=>Array(x).fill(3);switch(r%4){case 0:return[a(k)];case 1:return[[4,...a(k-1)],[2,2,2,...a(k-2)]];case 2:return[[2,2,...a(k-1)]];default:return[[2,...a(k)]];}}
 const small=Array.from({length:24},()=>({max:0n,seq:new Set()}));
 function enumSmall(x,cost,d){if(cost){const t=tr(x),key=digitCircle(d);for(let r=cost;r<=23;r++){let s=small[r];if(t>s.max){s.max=t;s.seq.clear();}if(t===s.max)s.seq.add(key);}}for(let a=1;a+1+cost<=23;a++)enumSmall(mul(x,C(a)),cost+a+1,d.concat(a));}enumSmall(I,0,[]);
 const pos=([a,b,c,d],ch)=>ch==="s"?[b,-a,d,-c]:ch==="t"?[a,b+a,c,d+c]:[a,b-a,c,d-c],spell=w=>canon([...w].reduce(pos,I));
 const rows=[];for(let r=1;r<=maxRadius;r++){
  if(r<=10){if(13481n**BigInt(2*r)+3n*10000n**BigInt(2*r)>=BigInt(2*r+1)**2n*10000n**BigInt(2*r))throw Error("parabolic upper gate");if(r>=2&&13481n**BigInt(2*r)>=(BigInt(2*r)**2n-3n)*10000n**BigInt(2*r))throw Error("small hyperbolic gate");
   rows.push({r,n:String(2*r),signed_loss:r===1?2:1,projective_loss:1,mode:'parabolic'});continue;}
  let ds=winners(r),n=tr(ds[0].map(C).reduce(mul,I));if(ds.some(d=>tr(d.map(C).reduce(mul,I))!==n))throw Error("max disagree");
  if(r<=23){const ns=ds.map(digitCircle).sort(),es=[...small[r].seq].sort();if(n!==small[r].max||ns.join(';')!==es.join(';'))throw Error("primitive maximizers mismatch");if((n*n-3n)*1000n*10000n**BigInt(2*r)<=894n*13481n**BigInt(2*r))throw Error("run gate");}
  const roots=new Set();for(const digits of ds){for(let s of [0,1]){const w=digits.concat(digits).map((a,i)=>(s+i)%2===0?'t'.repeat(a)+'s':'u'.repeat(a)+'s').join('');if(w.length!==2*r)throw Error("cost");for(let i=0;i<2*r;i++)roots.add(w.slice(i)+w.slice(0,i));}}
  const X=new Set(),V=new Map();function modkey(x){const a=x.map(v=>(v%n+n)%n).join(','),b=x.map(v=>(-v%n+n)%n).join(',');return a<b?a:b;}
  for(const w of roots){const x=spell(w.slice(0,r)),y=canon(inv(spell(w.slice(r))));let a=key(x),b=key(y),k=modkey(x);if(X.has(a)||a===b||k!==modkey(y))throw Error("pair");X.add(a);if(!V.has(k))V.set(k,new Set());V.get(k).add(a);V.get(k).add(b);}
  if([...V.values()].some(z=>z.size!==2))throw Error("third endpoint");
  const qloss=X.size-V.size,expected=r%4===0?4:r%4===1?2*r:r;if(qloss!==expected||roots.size!==2*expected)throw Error("first loss");
  rows.push({r,n:n.toString(),signed_loss:2*expected,projective_loss:expected,rooted_projective_relations:roots.size,mode:'hyperbolic'});
 }
 // Any equal-sign consecutive pair of surviving 2/3/4 runs lies below .894.
 for(let a=2;a<=4;a++)for(let b=2;b<=4;b++){let F=(a*b-1)**2+a*a+b*b+1,k=2*(a+b+2);if(BigInt(F)*1000n**2n*250n**BigInt(k)>=894n**2n*337n**BigInt(k))throw Error("same-sign Frobenius gate");}
 return {rational_gates:'pass',small_continuant_maximizers:'all costs through 23 enumerated',rows};
}

console.log(JSON.stringify(all_radius_extrema(80),null,2));
