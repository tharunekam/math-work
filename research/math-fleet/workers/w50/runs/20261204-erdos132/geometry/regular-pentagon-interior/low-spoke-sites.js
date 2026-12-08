'use strict';
function lowPentagonBank(K,F,boxes,makeField){
 const E=makeField([0n,1n],K,F,boxes,0),{I,C,zero,one,add,sub,mul,neg,sq,sign}=E,k=E.reduce([K.k]),p=[0,1,2,3,4].map(i=>K.pg(i,false,1n).map(E.reduce)),old=K.K.slice(0,2).map(E.reduce),P=[C(2),E.reduce([K.X[1]]),E.reduce([K.X[2]])],two=C(2);
 const vsub=(p,q)=>p.map((x,i)=>sub(x,q[i])),scale=(p,a)=>p.map(x=>mul(x,a)),dot=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),sqr=x=>{const q=I.mul(x,x);if(q[0]<0n)q[0]=0n;return q;},ki=E.at(k),dist=(p,q)=>I.add(sqr(I.sub(p[0],q[0])),I.mul(ki,sqr(I.sub(p[1],q[1])))),oiv=old.map(E.at),pins=p.map(q=>q.map(E.at)),out=[];
 function color(ivs){const rank=ivs.map((v,i)=>[v,i]).sort((l,r)=>l[0][0]<r[0][0]?-1:l[0][0]>r[0][0]?1:0),cs=Array(rank.length);let c=-1,high=null;for(const [v,i] of rank){if(high===null||v[0]>high){c++;high=v[1];}else if(v[1]>high)high=v[1];cs[i]=c;}return cs;}
 function save(pt,kind){const iv=E.enclose(pt),sp=pins.map(a=>dist(a,iv));if(!kind.startsWith('pin')&&new Set(color([...oiv,...sp])).size>5)return;
  const same=out.find(t=>t.iv.every((v,i)=>I.overlap(v,iv[i]))&&E.same(pt,t.pt));if(same){if(!same.kind.includes(kind))same.kind.push(kind);return;}out.push({pt,iv,sp,kind:[kind]});}
 function line(M,e,d,P,h,tag){const A=dot(d,d),v=vsub(M,scale(P,e)),B=dot(v,d),D=sub(sq(B),mul(A,sub(dot(v,v),mul(h,sq(e))))),s=sign(D);if(s<0)return;const o=vsub(scale(M,A),scale(d,B)),den=mul(e,A);save({o,dir:d,rad:D,den},tag);if(s)save({o,dir:d.map(neg),rad:D,den},tag);}
 const plain=(o,den=one)=>({o,den,dir:[zero,zero],rad:zero});
 p.forEach(q=>save(plain(q),'pin'));save(plain([zero,zero]),'center');
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){const v=vsub(p[i],p[j]),e=mul(two,dot(v,v)),d=[neg(mul(k,v[1])),v[0]];for(const h of old)for(const z of old)line(scale(v,sub(z,h)),e,d,p[i],h,'two-old');}
 for(const axis of p)for(const q of p)for(const h of old)line([zero,zero],one,axis,q,h,'axial-old');
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)for(let l=0;l<3;l++)for(let t=0;t<3;t++)if(l!==t){const a=sub(P[i],P[j]),b=sub(P[l],P[t]),den=sub(sq(b),sq(a));if(!sign(den))continue;
  const num=mul(b,sub(mul(P[i],b),mul(a,P[l])));for(const axis of p)save(plain(scale(axis,num),den),'double-match');}
 return {out,dist,color,oiv,E,pins};
}
module.exports={lowPentagonBank};
