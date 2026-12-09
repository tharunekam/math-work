'use strict';
const {field}=require('./cyclotomic-pin-incidence.js');
const assert=require('node:assert/strict');
const comb=(n,k)=>{const result=[];function visit(a,i){if(a.length===k){result.push(a);return;}for(let j=i;j<n;j++)visit(a.concat(j),j+1);}visit([],0);return result;};
const pairs=comb(6,2),triples=comb(6,3),quads=comb(6,4),fives=comb(6,5);
function algebra(h,supplied){
 const K=supplied||field(h),{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0),W=F(0,1);
 const pw=[O];for(let i=1;i<h;i++)pw.push(mul(pw.at(-1),W));
 const trim=a=>{while(a.length&&zero(a.at(-1)))a.pop();return a;},plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Z,b[i]||Z)));
 const minus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>sub(a[i]||Z,b[i]||Z)));
 const times=(a,b)=>{if(!a.length||!b.length)return [];let z=Array(a.length+b.length-1).fill(Z);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]=add(z[i+j],mul(a[i],b[j]));return trim(z);};
 const sc=(c,a)=>trim(a.map(t=>mul(c,t))),mon=a=>a.length?sc(div(O,a.at(-1)),a):[];
 function quotient(a,b){assert(b.length);a=a.slice();let q=Array(Math.max(0,a.length-b.length+1)).fill(Z),iv=div(O,b.at(-1));
  while(a.length>=b.length){let i=a.length-b.length,c=mul(a.at(-1),iv);q[i]=c;
   for(let j=0;j<b.length;j++)a[i+j]=sub(a[i+j],mul(c,b[j]));trim(a);}
  return [trim(q),a];
 }
 const gcd=(a,b)=>{while(b.length){if(b.length===1)return [O];[a,b]=[b,quotient(a,b)[1]];}return mon(a);};
 const key=a=>a.map(t=>t.toJSON()).join(';'),parse=a=>a.map(t=>{const [v,d]=t.split('/');return K.fromCoefficients(v.split(',').map(BigInt),BigInt(d));});
 return {...K,O,Z,pw,trim,plus,minus,times,sc,mon,quotient,gcd,key,parse};
}
function chart(M,name,expected=7){
 const K=algebra(M.torsion,M.ground),{F,O,Z,pw,add,sub,mul,trim,plus,minus,times,sc,mon,gcd,key}=K;
 const P=M.pinPoints||[[Z,Z],...M.pins.map(([,k])=>[pw[k],pw[(M.torsion-k)%M.torsion]])],old=[];
 for(const [i,j] of comb(5,2)){const n=mul(sub(P[i][0],P[j][0]),sub(P[i][1],P[j][1]));if(!old.some(t=>K.zero(sub(t,n))))old.push(n);}
 const [kind,aa,bb]=name.split('-'),i=Number(aa),j=Number(bb),[u,v]=P[i],x=[Z,O];let J,Y;
 if(kind==='circle'){J=[sub(Z,u),O];Y=plus(sc(v,J),[old[j]]);}
 else{const [a,b]=P[j];J=[sub(a,u)];Y=trim([sub(mul(a,b),mul(u,v)),sub(v,b)]);}
 const S=[...P.map(([a,b])=>[sc(a,J),sc(b,J)]),[times(x,J),Y]];
 const ds=(i,j)=>times(minus(S[i][0],S[j][0]),minus(S[i][1],S[j][1])),H=[],hmap=new Set();
 for(const [i,j] of pairs){const d=ds(i,j),k=key(d);if(!hmap.has(k)){hmap.add(k);H.push(d);}}
 if(expected!==null)assert.equal(H.length,expected);
 const det=(a,b,c,d)=>minus(times(a,d),times(b,c));
 const cross=(i,j,k)=>det(minus(S[j][0],S[i][0]),minus(S[j][1],S[i][1]),minus(S[k][0],S[i][0]),minus(S[k][1],S[i][1]));
 const norm=S.map(([a,b])=>times(a,b)),D=triples.map(t=>cross(...t));
 const bad=[J,...H,...comb(H.length,2).map(([i,j])=>minus(H[i],H[j]))];
 for(const q of quads)bad.push(comb(4,3).map(t=>cross(...t.map(i=>q[i]))).reduce(gcd,[]));
 function circle(i,j,k,l){return plus(plus(times(cross(i,j,k),minus(norm[l],norm[i])),times(cross(i,k,l),minus(norm[j],norm[i]))),times(cross(i,l,j),minus(norm[k],norm[i])));}
 for(const q of fives)bad.push(comb(5,4).map(t=>circle(...t.map(i=>q[i]))).reduce(gcd,[]));
 return {K,S,H,D,bad,allBad:bad.some(t=>!t.length),J};
}
const pcache=new Map(),gcdInt=(a,b)=>b?gcdInt(b,a%b):a;
function primeList(h){
 if(pcache.has(h))return pcache.get(h);const all=[];for(let p=1009;p<45000;p++){
  if((p-1)%h)continue;let yes=true;for(let k=2;k*k<=p;k++)if(!(p%k)){yes=false;break;}if(!yes)continue;
  const mod=a=>((a%p)+p)%p,pow=(a,n)=>{let b=1;for(a=mod(a);n;n=Math.floor(n/2)){if(n%2)b=mod(a*b);a=mod(a*a);}return b;};
  let w;for(let i=2;;i++){w=pow(i,(p-1)/h);if(!Array.from({length:h-1},(_,j)=>j+1).some(j=>pow(w,j)===1))break;}
  const inv=a=>{if(!mod(a))throw Error('prime denominator');return pow(a,p-2);};
  all.push({p,w,mod,inv}); 
 }
 pcache.set(h,all);return all;
}
function finite(S,H,p){
 const mod=t=>((t%p)+p)%p,hues=new Set(H),dist=(a,b)=>mod((a[0]-b[0])*(a[1]-b[1]));
 const mask=new Set(S.map(x=>x[0]*p+x[1])),bank=new Map(),old=new Set(comb(5,2).map(([i,j])=>dist(S[i],S[j])));
 const pinNorm=S.map(([a,b])=>mod(a*b)),tset=[];
 const inv=a=>{let i=p,j=mod(a),u=0,v=1;while(j){const q=Math.floor(i/j);[i,j]=[j,i-q*j];[u,v]=[v,u-q*v];}return mod(u);};
 function accept(q){
  const k=q[0]*p+q[1];if(bank.has(k)||mask.has(k))return;
  const sp=S.map(t=>dist(q,t));if(new Set(sp.slice(0,5).filter(d=>!old.has(d))).size===5)return;
  const fresh=new Set(sp.filter(d=>!hues.has(d)));if(fresh.size<=8-H.length)bank.set(k,{q,f:fresh.size?[...fresh][0]:-1});
 }
 for(let t=0;t<triples.length;t++){
  const [i,j,k]=triples[t],a=S[j][1]-S[i][1],b=S[j][0]-S[i][0],c=S[k][1]-S[i][1],d=S[k][0]-S[i][0],den=mod(a*d-b*c);
  if(!den)continue;const v=inv(den),A=mod(d*v),B=mod(-b*v),C=mod(-c*v),D=mod(a*v),r=pinNorm[j]-pinNorm[i],s=pinNorm[k]-pinNorm[i];
  const recover=(f,g)=>[mod(A*f+B*g),mod(C*f+D*g)];
  accept(recover(r,s));tset.push({t,i,j,k,r,s,recover,mask:(1<<i)|(1<<j)|(1<<k)});
 }
 let todo=quads.map(a=>a.reduce((a,j)=>a|(1<<j),0));
 while(todo.length){const best=tset.reduce((r,t)=>{const n=todo.filter(s=>(s&t.mask)===t.mask).length;return n>r.n?{n,t}:r;},{n:0,t:null});
  assert(best.n);const {i,r,s,recover}=best.t;todo=todo.filter(v=>(v&best.t.mask)!==best.t.mask);
  for(const f of H)for(const g of H)for(const h of H){const q=recover(r+f-g,s+f-h);if(dist(q,S[i])===f)accept(q);}
 }
 const B=[...bank.values()];
 if(B.length<11)return {bank:B.length,upper:6+B.length};
 const ed=B.map((q,j)=>B.slice(0,j).map(z=>{const d=dist(q.q,z.q);return hues.has(d)?-1:d;}));let best=0;
 function dfs(c,tail,f){best=Math.max(best,c.length);for(let k=0;k<tail.length;k++){if(c.length+tail.length-k<=best)break;
  const j=tail[k];let fresh=f,ok=true;for(const d of [B[j].f,...c.map(t=>ed[j][t])]){
   if(d===-1)continue;if(H.length===8){ok=false;break;}if(fresh===-1)fresh=d;else if(fresh!==d){ok=false;break;}}
  if(ok)dfs([...c,j],tail.slice(k+1),fresh);
 }}
 dfs([],B.map((_,i)=>i),-1);return {bank:B.length,upper:6+best};
}
module.exports={algebra,chart,primeList,finite};
