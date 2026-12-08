'use strict';
function gradeOneOldReal(atom,ker,hue,K,F,boxes,makeField){
 const f=atom.f.split(',').map(BigInt),lc=f.at(-1),n=f.length-1;if(lc<=0n)throw Error('positive leading coefficient required');const zpoly=f.map((a,i)=>i===n?1n:a*lc**BigInt(n-1-i)),roots=boxes(zpoly,F,128).boxes,out=[];
 for(let j=0;j<roots.length;j++){
  const E=makeField(zpoly,K,F,boxes,j),{I,C,zero,one,add,sub,mul,neg,sq,sign}=E,k=E.reduce([K.k]),lift=p=>E.reduce(p.map((a,i)=>K.times(a,K.C(lc**BigInt(2-i))))),d=lift(ker.d),w=ker.w.map(lift),old=ker.base.map(a=>mul(d,lift(a))),di=sq(d),two=C(2),four=C(4);
  if(old.some((a,i)=>!sign(a)||old.slice(0,i).some(b=>!sign(sub(a,b))))){out.push({root:j,lower:true});continue;}
  const dot=(p,q)=>add(mul(p[0],q[0]),mul(k,mul(p[1],q[1]))),p=K.X.map((x,i)=>[E.reduce([x]),E.reduce([K.Y[i]])]),scale=(p,a)=>p.map(q=>mul(q,a)),plain=(o,den=one)=>({o,den,rad:zero,dir:[zero,zero]});
  if(sign(sub(dot(w,w),mul(four,di)))===0){out.push({root:j,sixOnPinCircle:true});continue;}
  const anchors=p.map(u=>scale(u,d)).concat([w]),ivPins=anchors.map(q=>q.map(E.at)),ivOld=old.map(E.at),ki=E.at(k),sqi=x=>{const v=I.mul(x,x);if(v[0]<0n)v[0]=0n;return v;},dist=(p,q)=>I.add(sqi(I.sub(p[0],q[0])),I.mul(ki,sqi(I.sub(p[1],q[1]))));
  function colors(vs){const order=vs.map((v,i)=>[v,i]).sort(([a],[b])=>a[0]<b[0]?-1:a[0]>b[0]?1:0),cl=Array(vs.length);let h=null,i=-1;for(const [v,j] of order){if(h===null||h<v[0]){i++;h=v[1];}else if(h<v[1])h=v[1];cl[j]=i;}return cl;}
  const all=[];
  function save(pt){const iv=E.enclose(pt),boundary=ivPins.map(u=>dist(u,iv));if(new Set(colors(ivOld.concat(boundary.filter(b=>b[0]>0n)))).size>8)return;if(all.some(q=>q.iv.every((v,i)=>I.overlap(v,iv[i]))&&E.same(q.pt,pt)))return;all.push({pt,iv});}
  anchors.forEach(q=>save(plain(q)));if(all.length!==6)throw Error('initial pin loss');save(plain([zero,zero]));
  for(let a=0;a<5;a++)for(const signR of [1,-1]){const [x,y]=p[a],Y=signR===1?w[1]:neg(w[1]);save(plain([sub(mul(x,w[0]),mul(k,mul(y,Y))),add(mul(y,w[0]),mul(x,Y))],two));}
  for(const i of atom.rational){const q=ker.candidates[i];save(plain(q.xy.map(lift),C(q.den)));}
  const T=[two,p[1][0],p[2][0]];for(const i of atom.axial){const ax=Math.floor(i/18),j=Math.floor(i/6)%3,h=i%6,A=T[j],D=add(mul(di,sub(sq(A),four)),old[h]),sg=sign(D);if(sg<0)continue;
   const o=scale(p[ax],mul(A,d));save({o,dir:p[ax],rad:D,den:two});if(sg)save({o,dir:p[ax].map(neg),rad:D,den:two});}
  const vs=ivOld.slice(),ed=all.map((u,i)=>all.slice(0,i).map(v=>{const n=vs.length;vs.push(dist(u.iv,v.iv));return n;})),color=colors(vs);
  for(const a of ed)for(let j=0;j<a.length;j++)a[j]=color[a[j]];const known=new Set(color.slice(0,6));if(known.size!==6)throw Error('known distances insufficiently separated');
  let maximum=6,nodes=0;const large=[];function visit(a,start,H){nodes++;maximum=Math.max(maximum,a.length);if(a.length>=17)large.push(a.slice());for(let i=start;i<all.length;i++){if(a.length+all.length-i<Math.min(maximum+1,17))break;const v=new Set(H);for(const j of a){v.add(ed[i][j]);if(v.size>8)break;}if(v.size<=8)visit([...a,i],i+1,v);}}
  visit([0,1,2,3,4,5],6,known);out.push({root:j,individual:all.length,maximum,nodes,large});
 }return {f:atom.f,out};
}
module.exports={gradeOneOldReal};
