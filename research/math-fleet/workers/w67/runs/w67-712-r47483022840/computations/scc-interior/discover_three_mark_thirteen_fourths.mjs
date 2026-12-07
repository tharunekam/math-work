function baseSearch(qdom,N=0,M=0,kind="all"){const [top,secondary,minTop,lowerSecondary]=qdom,root=[[minTop,top],[lowerSecondary,secondary],[0,.5],[1/3,2/3],[0,1]];
function upper(q){let [[a,A],[b,B],[z,Z],[r,R],[t,T]]=q;B=Math.min(B,A);if(b>A+1e-12)return -Infinity;a=Math.min(A,Math.max(a,b));b=Math.min(B,b);
const Lo=Math.max(0,(a-1)*(b-1)-1+z),Hi=(A-1)*(B-1)-1+Z;if(Hi< -1e-12)return -Infinity;
const zal=z*r,zah=Z*R,zbl=z*(1-R),zbh=Z*(1-r);
const alow=zal/2,ahi=Math.max(0,Math.min(1,2-2/(3*R))),blow=zbl/B,bhi=Math.max(0,Math.min(1,2-2/(3*(1-r))));if(alow>ahi+1e-12||blow>bhi+1e-12)return -Infinity;
const ttwo=Lo**2*Math.min(t*(1-t),T*(1-T)),zprod=Z*Z*Math.max(r*(1-r),R*(1-R),r<=.5&&R>=.5?.25:0);
let ml=N?N/(N-1):1, ms=M?M/(M-1):1;
if(kind==="mark"){const h=ahi>0?zal/ahi:0,rhoA=1/N+N/(3*(N-3))*Math.max(0,h/A-3/N)**2,
 rhoB=Math.max(1/M,1/7+(7/24)*Math.max(0,12/7-(3-zal)/b)**2);
 if(rhoA>=1||rhoB>=1)return -Infinity;ml=1/(1-rhoA);ms=1/(1-rhoB);}
const y=1/4,cl=2-8*y/(a*b),cu=2-8*y/(A*B);if(cl<0)throw Error('invalid tangent');const zeroSq=(x,y)=>x>0?x*x:y<0?y*y:0;
function row(a,A,b,B,za,ZA,zb,ZB,ta,TA,dbHi,m){const l0lo=1-Z+((a-1)*za+ta+zb)/A,l0hi=1-z+((A-1)*ZA+TA+ZB)/a,ll=1-Z+((a-1)*za+ta+zb*(1-dbHi))/A;
return {base:cu*A*(B-1)*TA+4*y*y-4*m*l0lo*l0lo-cl*zeroSq(ta-ZA,TA-za),own:cu*A,other:8*m*l0hi/a,curve:4*m*zb/(A*A),win:cl*a,wop:8*m*ll/A};}
const X=row(a,A,b,B,zal,zah,zbl,zbh,Lo*t,Hi*T,bhi,ml),Y=row(b,B,a,A,zbl,zbh,zal,zah,Lo*(1-T),Hi*(1-t),ahi,ms);
function score(p,q,zl,zh,dl,dh){const d=q===0?(p>=0?dh:dl):Math.max(dl,Math.min(dh,p/(2*q))),x=d*(p-q*d);return (x<0?zl:zh)*x;}
function lowerTriple(a,A,b,B,c,C){const p=Math.min(a*b,a*B,A*b,A*B),P=Math.max(a*b,a*B,A*b,A*B);return Math.min(p*c,p*C,P*c,P*C);}
 const covA=lowerTriple(1-2/a,1-2/A,zal,zah,Lo*t-zah,Hi*T-zal),covB=lowerTriple(1-2/b,1-2/B,zbl,zbh,Lo*(1-T)-zbh,Hi*(1-t)-zbl);
 const cp=1-1/a-1/b,covCross=cp*(cp<0?zprod:z*z*Math.min(r*(1-r),R*(1-R)));
 const Clo=(a+Lo*t-zah)*(b+Lo*(1-T)-zbh)/(A*B),Chi=(A+Hi*T-zal)*(B+Hi*(1-t)-zbl)/(a*b);let best=Infinity;
 for(const w of [.25,.375,.5,.625,.75]){
  const mixA=w*X.win+(1-w)*Y.wop,mixB=w*X.wop+(1-w)*Y.win;
  for(const [lambda,delta] of [[.75,.5],[.5,.375],[1,.25]]){
   const wA=mixA-6*delta*zbh/b,wB=mixB-6*delta*zah/a;if(wA<=0||wB<=0)continue;
   const eta=Math.min(wA/(A-1),wB/(B-1));const z1=4*(1-w)*ms/(B*B*(A-1)**2),z2=4*w*ml/(A*A*(B-1)**2),z3=eta/(2*((A-1)*(B-1))**2);
   const penalty=ttwo*ttwo*Math.max(4/((A*(B-1))**2/(w*ml)+(B*(A-1))**2/((1-w)*ms)),Math.min(z1,z2,z3));const center=w*X.base+(1-w)*Y.base-eta*ttwo-penalty;
   const l=1-lambda,ca=lambda+l*(B-1),cb=lambda+l*(A-1),cla=lambda+l*(b-1),clb=lambda+l*(a-1);
   const c=Z*(ca*(4-6*R)+cb*(6*R-2))+6*l*zprod;
   const pa=9*(lambda-delta)**2*(A-1)/wB,pb=9*(lambda-delta)**2*(B-1)/wA;
   const P=w*X.own+(1-w)*Y.other+pa-3*clb-3*delta*(a-2+2*zbl/B)+9*delta*delta*A/(8*w);
   const Q=w*X.other+(1-w)*Y.own+pb-3*cla-3*delta*(b-2+2*zal/A)+9*delta*delta*B/(8*(1-w));
   const C=pa+(1-w)*Y.curve+3*l,V=pb+w*X.curve+3*l;
   const ov=-3*delta*(covA+covB+2*covCross)-9*delta*delta/8*(zal*zal/w+zbl*zbl/(1-w));
   best=Math.min(best,center+c+score(P,C,zal,zah,alow,ahi)+score(Q,V,zbl,zbh,blow,bhi)+ov-4*zeroSq(Clo-2*y,Chi-2*y)/(6+1/w+1/(1-w)));
  }
 }return best;}
function split(q,i){const v=(q[i][0]+q[i][1])/2;return [q.map((p,j)=>j===i?[p[0],v]:p),q.map((p,j)=>j===i?[v,p[1]]:p)];}
const tokens=[];let nodes=0,maxDepth=0;
function visit(q,d){nodes++;maxDepth=Math.max(maxDepth,d);if(nodes>1200000||d>65)throw Error(JSON.stringify({nodes,d,q,v:upper(q)}));const v=upper(q);if(v< -1e-7){tokens.push(".");return;}
let best=Infinity,index=0;for(let i=0;i<5;i++){if(q[i][1]-q[i][0]<1e-8)continue;const [x,y]=split(q,i).map(upper).map(z=>Math.max(-2,z)),s=x+y+2*Math.max(x,y);if(s<best){best=s;index=i;}}tokens.push(String(index));for(const b of split(q,index))visit(b,d+1);}visit(root,0);return {path:tokens.join(''),nodes,maxDepth};}
function partialSearch(qdom,N=0,M=0,kind="all"){const [top,secondary,minTop,lowerSecondary,sl]=qdom,root=[[minTop,top],[lowerSecondary,secondary],[0,.5],[1/3,2/3],[sl/4,(sl+1)/4]];
function upper(q){let [[a,A],[b,B],[z,Z],[r,R],[t,T]]=q;B=Math.min(B,A);if(b>A+1e-12)return -Infinity;a=Math.min(A,Math.max(a,b));b=Math.min(B,b);
const Lo=Math.max(0,(a-1)*(b-1)-1+z),Hi=(A-1)*(B-1)-1+Z;if(Hi< -1e-12)return -Infinity;
const zal=z*r,zah=Z*R,zbl=z*(1-R),zbh=Z*(1-r);
const alow=zal/2,ahi=Math.max(0,Math.min(1,2-2/(3*R))),blow=zbl/B,bhi=Math.max(0,Math.min(1,2-2/(3*(1-r))));if(alow>ahi+1e-12||blow>bhi+1e-12)return -Infinity;
const ttwo=Lo**2*Math.min(t*(1-t),T*(1-T)),zprod=Z*Z*Math.max(r*(1-r),R*(1-R),r<=.5&&R>=.5?.25:0);
let ml=N?N/(N-1):1, ms=M?M/(M-1):1;
if(kind==="mark"){const h=ahi>0?zal/ahi:0,rhoA=1/N+N/(3*(N-3))*Math.max(0,h/A-3/N)**2,
 rhoB=Math.max(1/M,1/7+(7/24)*Math.max(0,12/7-(3-zal)/b)**2);
 if(rhoA>=1||rhoB>=1)return -Infinity;ml=1/(1-rhoA);ms=1/(1-rhoB);}
const y=1/4,cl=2-8*y/(a*b),cu=2-8*y/(A*B);if(cl<0)throw Error('invalid tangent');const zeroSq=(x,y)=>x>0?x*x:y<0?y*y:0;
function row(a,A,b,B,za,ZA,zb,ZB,ta,TA,dbHi,m){const l0lo=1-Z+((a-1)*za+ta+zb)/A,l0hi=1-z+((A-1)*ZA+TA+ZB)/a,ll=1-Z+((a-1)*za+ta+zb*(1-dbHi))/A;
return {base:cu*A*(B-1)*TA+4*y*y-4*m*l0lo*l0lo-cl*zeroSq(ta-ZA,TA-za),own:cu*A,other:8*m*l0hi/a,curve:4*m*zb/(A*A),win:cl*a,wop:8*m*ll/A};}
const X=row(a,A,b,B,zal,zah,zbl,zbh,Lo*t,Hi*T,bhi,ml),Y=row(b,B,a,A,zbl,zbh,zal,zah,Lo*(1-T),Hi*(1-t),ahi,ms);
function score(p,q,zl,zh,dl,dh){const d=q===0?(p>=0?dh:dl):Math.max(dl,Math.min(dh,p/(2*q))),x=d*(p-q*d);return (x<0?zl:zh)*x;}
function lowerTriple(a,A,b,B,c,C){const p=Math.min(a*b,a*B,A*b,A*B),P=Math.max(a*b,a*B,A*b,A*B);return Math.min(p*c,p*C,P*c,P*C);}
 const covA=lowerTriple(1-2/a,1-2/A,zal,zah,Lo*t-zah,Hi*T-zal),covB=lowerTriple(1-2/b,1-2/B,zbl,zbh,Lo*(1-T)-zbh,Hi*(1-t)-zbl);
 const cp=1-1/a-1/b,covCross=cp*(cp<0?zprod:z*z*Math.min(r*(1-r),R*(1-R)));
 const Clo=(a+Lo*t-zah)*(b+Lo*(1-T)-zbh)/(A*B),Chi=(A+Hi*T-zal)*(B+Hi*(1-t)-zbl)/(a*b);let best=Infinity;
 for(const w of [.25,.375,.5,.625,.75]){
  const mixA=w*X.win+(1-w)*Y.wop,mixB=w*X.wop+(1-w)*Y.win;
  for(const [lambda,delta] of [[.75,.5],[.5,.375],[1,.25]]){
   const wA=mixA-6*delta*zbh/b,wB=mixB-6*delta*zah/a;if(wA<=0||wB<=0)continue;
   const eta=Math.min(wA/(A-1),wB/(B-1));const z1=4*(1-w)*ms/(B*B*(A-1)**2),z2=4*w*ml/(A*A*(B-1)**2),z3=eta/(2*((A-1)*(B-1))**2);
   const penalty=ttwo*ttwo*Math.max(4/((A*(B-1))**2/(w*ml)+(B*(A-1))**2/((1-w)*ms)),Math.min(z1,z2,z3));const center=w*X.base+(1-w)*Y.base-eta*ttwo-penalty;
   const l=1-lambda,ca=lambda+l*(B-1),cb=lambda+l*(A-1),cla=lambda+l*(b-1),clb=lambda+l*(a-1);
   const c=Z*(ca*(4-6*R)+cb*(6*R-2))+6*l*zprod;
   const pa=9*(lambda-delta)**2*(A-1)/wB,pb=9*(lambda-delta)**2*(B-1)/wA;
   const P=w*X.own+(1-w)*Y.other+pa-3*clb-3*delta*(a-2+2*zbl/B)+9*delta*delta*A/(8*w);
   const Q=w*X.other+(1-w)*Y.own+pb-3*cla-3*delta*(b-2+2*zal/A)+9*delta*delta*B/(8*(1-w));
   const C=pa+(1-w)*Y.curve+3*l,V=pb+w*X.curve+3*l;
   const ov=-3*delta*(covA+covB+2*covCross)-9*delta*delta/8*(zal*zal/w+zbl*zbl/(1-w));
   best=Math.min(best,center+c+score(P,C,zal,zah,alow,ahi)+score(Q,V,zbl,zbh,blow,bhi)+ov-4*zeroSq(Clo-2*y,Chi-2*y)/(6+1/w+1/(1-w)));
  }
 }return best;}
function split(q,i){const v=(q[i][0]+q[i][1])/2;return [q.map((p,j)=>j===i?[p[0],v]:p),q.map((p,j)=>j===i?[v,p[1]]:p)];}
const tokens=[];let nodes=0,maxDepth=0;
function visit(q,d){nodes++;maxDepth=Math.max(maxDepth,d);if(nodes>1200000||d>65)throw Error(JSON.stringify({nodes,d,q,v:upper(q)}));const v=upper(q);if(v< -1e-7){tokens.push(".");return;}
let best=Infinity,index=0;for(let i=0;i<5;i++){if(q[i][1]-q[i][0]<1e-8)continue;const [x,y]=split(q,i).map(upper).map(z=>Math.max(-2,z)),s=x+y+2*Math.max(x,y);if(s<best){best=s;index=i;}}tokens.push(String(index));for(const b of split(q,index))visit(b,d+1);}visit(root,0);return {path:tokens.join(''),nodes,maxDepth};}
function pack(code){let c=0,lookup=new Map(),nodes=[];function read(){let v=code[c++];if(v===".")return 0;let l=read(),r=read(),key=[v,l,r].join(',');if(!lookup.has(key)){nodes.push([Number(v),l,r]);lookup.set(key,nodes.length)}return lookup.get(key)}const root=read();if(c!==code.length)throw Error('extra tree data');let b=[];function varint(n){do{const m=Math.floor(n/128);b.push(n%128+(m?128:0));n=m;}while(n)}for(const [i,l,r]of nodes){varint(5*l+i);varint(r)}varint(root);const a='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let o=[];for(let i=0;i<b.length;i+=3){let x=b[i]*65536+(b[i+1]||0)*256+(b[i+2]||0);o.push(a[x>>>18],a[x>>>12&63],i+1<b.length?a[x>>>6&63]:'=',i+2<b.length?a[x&63]:'=')}return {root,unique:nodes.length,path:o.join('')}}
const ds=[[[3,1],[25,8],[6,5],[19,10]],[[3,1],[25,8],[19,10],[21,10]],[[25,8],[13,4],[6,5],[19,10]],[[25,8],[13,4],[19,10],[2,1]],[[25,8],[51,16],[2,1],[41,20]],[[25,8],[51,16],[41,20],[21,10]],[[51,16],[13,4],[2,1],[41,20]],[[51,16],[13,4],[41,20],[21,10]]];for(const [i,b] of ds.entries()){let [al,au,bl,bu]=b.map(([p,q])=>p/q),path;if(i===7){const s=[0,1,2,3].map(k=>partialSearch([au,bu,al,bl,k],0,0,"all").path);path="44"+s[0]+s[1]+"4"+s[2]+s[3];}else{path=baseSearch([au,bu,al,bl],0,0,"all").path;}console.log(JSON.stringify({bounds:b,nodes:path.length,dictionary:pack(path)}));}
