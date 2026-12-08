'use strict';
function highConicFrameData(K){
 const {C,X,Y,k,times,minus,conj}=K,gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,frames=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){
 const A=times(C(2),minus(X[j],X[i])),B=times(C(2),times(k,minus(Y[j],Y[i]))),C1=times(C(2),minus(X[l],X[i])),D=times(C(2),times(k,minus(Y[l],Y[i]))),det=minus(times(A,D),times(B,C1)),inv=conj(det),n=times(det,inv);if(n[1]||!n[0])throw Error('singular pentagon triple');
 frames.push({i,j,l,den:n[0],coef:[D,minus(K.Z,B),minus(K.Z,C1),A].map(x=>times(x,inv))});}
 const L=frames.reduce((s,v)=>s/gcd(s,v.den)*v.den,1n),den=L<0n?-L:L;return {L:den,frames:frames.map(q=>({...q,coef:q.coef.map(x=>times(x,C(den/q.den)))}))};
}
function gradeHighConic(ch,f,root,K,F,boxes,makeField,frames){
 const lc=f.at(-1),n=f.length-1,monic=f.map((a,i)=>i===n?1n:a*lc**BigInt(n-1-i)),E=makeField(monic,K,F,boxes,root),{I,C,add,sub,mul,sq,sign,zero}=E,k=E.reduce([K.k]),lift=(p,d)=>E.reduce(p.map((a,i)=>K.times(a,K.C(lc**BigInt(d-i))))),d=lift(ch.den,2);if(!sign(d))return {root,pole:true};
 const w=ch.w.map(p=>lift(p,2)),r=lift(ch.rn,2),d2=sq(d),old=ch.base.map(p=>lift(p,4)),extra=lift(ch.next,4),dot=(a,b)=>add(mul(a[0],b[0]),mul(k,mul(a[1],b[1])));
 if(old.some((a,i)=>!sign(a)||old.slice(0,i).some(b=>!sign(sub(a,b))))||!sign(sub(dot(w,w),mul(C(4),d2)))||!sign(r)||!sign(sub(sq(r),d2))||old.slice(0,2).some(b=>!sign(sub(b,extra))))return {root,lower:true};
 const full=old.some(b=>!sign(sub(b,extra)))?old:[...old,extra],p=K.X.map((x,i)=>[E.reduce([x]),E.reduce([K.Y[i]])]),scaled=(p,v)=>p.map(x=>mul(x,v)),minus=(p,q)=>p.map((x,i)=>sub(x,q[i]));
 const edgeSeed=p.map(u=>{const v=minus(w,scaled(u,r));return dot(v,v);});if(full.length===8&&!edgeSeed.some(a=>full.some(b=>!sign(sub(a,b)))))return {root,seedFails:true};
 const L=C(frames.L),pd=mul(L,d2),wc=scaled(w,mul(L,d)),pins=p.map(u=>scaled(u,pd)),anchors=[...pins,wc],sqFactor=mul(sq(L),d2),value=full.map(q=>E.at(mul(q,sqFactor))),ivFull=full.map(E.at),ivAnch=anchors.map(q=>q.map(E.at)),ki=E.at(k);
 const isq=x=>{const z=I.mul(x,x);if(z[0]<0n)z[0]=0n;return z;},dist=(p,q)=>I.add(isq(I.sub(p[0],q[0])),I.mul(ki,isq(I.sub(p[1],q[1]))));
 function coloring(vs){const sorted=vs.map((v,i)=>[v,i]).sort(([a],[b])=>a[0]<b[0]?-1:a[0]>b[0]?1:0),ret=[];let h=null,i=-1;for(const [v,j] of sorted){if(h===null||v[0]>h){h=v[1];i++;}else if(v[1]>h)h=v[1];ret[j]=i;}return ret;}
 const sites=anchors.map((q,i)=>({q,iv:ivAnch[i]}));
 function accept(iv,qfun){const ds=ivAnch.map(a=>dist(a,iv)).filter(d=>d[0]>0n);
  if(full.length===8?!ds.every(d=>value.some(v=>I.overlap(d,v))):new Set(coloring(value.concat(ds))).size>8)return;
  let pt;for(const q of sites)if(q.iv.every((v,i)=>I.overlap(v,iv[i]))){pt??=qfun();if(pt.every((v,i)=>!sign(sub(v,q.q[i]))))return;}sites.push({q:pt||qfun(),iv});}
 accept([I.c(0),I.c(0)],()=>[zero,zero]);
 for(const fr of (full.length===8?frames.frames.slice(0,1):frames.frames)){const coef=fr.coef.map(q=>E.reduce([q])),iv=coef.map(E.at);
  for(let i=0;i<full.length;i++)for(let j=0;j<full.length;j++)for(let l=0;l<full.length;l++){const A=I.sub(ivFull[i],ivFull[j]),B=I.sub(ivFull[i],ivFull[l]),xy=[I.add(I.mul(iv[0],A),I.mul(iv[1],B)),I.add(I.mul(iv[2],A),I.mul(iv[3],B))];if(!I.overlap(dist(xy,ivAnch[fr.i]),value[i]))continue;
   accept(xy,()=>{const a=sub(full[i],full[j]),b=sub(full[i],full[l]);return [add(mul(coef[0],a),mul(coef[1],b)),add(mul(coef[2],a),mul(coef[3],b))];});
  }
 }
 const vals=value.slice(),ids=sites.map((v,i)=>sites.slice(0,i).map(q=>{const j=vals.length;vals.push(dist(v.iv,q.iv));return j;})),cl=coloring(vals),known=new Set(cl.slice(0,full.length));if(known.size!==full.length)throw Error('initial hues insufficiently separated');
 const edge=ids.map(z=>z.map(j=>cl[j]));let maximum=6,nodes=0;const large=[];
 function visit(p,start,s){nodes++;maximum=Math.max(maximum,p.length);if(p.length>=17)large.push(p.slice());for(let i=start;i<sites.length;i++){if(p.length+sites.length-i<Math.min(maximum+1,17))break;const h=new Set(s);for(const j of p){h.add(edge[i][j]);if(h.size>8)break;}if(h.size<=8)visit([...p,i],i+1,h);}}visit([0,1,2,3,4,5],6,known);
 return {root,hues:full.length,individual:sites.length,maximum,nodes,large};
}
module.exports={highConicFrameData,gradeHighConic};
