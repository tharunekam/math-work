function discover(qdom,N=0,M=0,kind="all"){const [top,secondary,minTop,lowerSecondary]=qdom,root=[[minTop,top],[lowerSecondary,secondary],[0,.5],[1/3,2/3],[0,1]];
const tol=minTop>=25/8?1e-12:0;function upper(q){let [[a,A],[b,B],[z,Z],[r,R],[t,T]]=q;B=Math.min(B,A);if(b>A)return -Infinity;
const Lo=Math.max(0,(a-1)*(b-1)-1+z),Hi=(A-1)*(B-1)-1+Z;if(Hi< -tol)return -Infinity;
const zal=z*r,zah=Z*R,zbl=z*(1-R),zbh=Z*(1-r);
if (zbl>6.5-2*a+tol)return -Infinity;
const s0=2*a-4+zbl,h0=Math.max(.8,s0-1.5);if(h0>1+tol)return -Infinity;const rheavy=Math.ceil(4096*Math.sqrt(Math.max(0,.75*(h0-.5)*(1-h0))))/4096,rMarks=Math.max(zal,2*zal-rheavy);const alow=Math.max(zal/2,zal>0?(Math.max(0,zal-rheavy))**2/Math.max(zah,1e-20):0),ahi=Math.max(0,Math.min(1,2-2/(3*R))),blow=zbl/B,bhi=Math.max(0,Math.min(1,2-2/(3*(1-r))));if(alow>ahi+tol||blow>bhi+tol)return -Infinity;
const ttwo=Lo**2*Math.min(t*(1-t),T*(1-T)),zprod=Z*Z*Math.max(r*(1-r),R*(1-R),r<=.5&&R>=.5?.25:0);
let ml=N?N/(N-1):1, ms=M?M/(M-1):1;
if(kind==="mark"){const h=ahi>0?zal/ahi:0,rhoA=1/N+N/(3*(N-3))*Math.max(0,h/A-3/N)**2,
 rhoB=Math.max(1/M,1/7+(7/24)*Math.max(0,12/7-(3-rMarks)/b)**2);
 if(rhoA>=1||rhoB>=1)return -Infinity;let ss=2*a-4+zbl;if(ss>2.5+tol)return -Infinity;let hh=Math.max(.8,ss-1.5);const other=Math.max(0,a-2.5),rhoSingle=(hh*hh+(ss-hh)**2/3+other*other/11)/(A*A);ml=1/(1-Math.max(rhoA,rhoSingle));ms=1/(1-rhoB);}
const zeroSq=(x,y)=>x>0?x*x:y<0?y*y:0;
function row(a,A,b,B,za,ZA,zb,ZB,ta,TA,dbHi,m){const l0lo=1-Z+((a-1)*za+ta+zb)/A,l0hi=1-z+((A-1)*ZA+TA+ZB)/a,ll=1-Z+((a-1)*za+ta+zb*(1-dbHi))/A;
return {base:2*A*(B-1)*TA-4*m*l0lo*l0lo-2*zeroSq(ta-ZA,TA-za),own:2*A,other:8*m*l0hi/a,curve:4*m*zb/(A*A),win:2*a,wop:8*m*ll/A};}
const X=row(a,A,b,B,zal,zah,zbl,zbh,Lo*t,Hi*T,bhi,ml),Y=row(b,B,a,A,zbl,zbh,zal,zah,Lo*(1-T),Hi*(1-t),ahi,ms);
function score(p,q,zl,zh,dl,dh){const d=q===0?(p>=0?dh:dl):Math.max(dl,Math.min(dh,p/(2*q))),x=d*(p-q*d);return (x<0?zl:zh)*x;}
let best=Infinity;
 for(const w of [0,.25,.5,.75,1]){const wA=w*X.win+(1-w)*Y.wop,wB=w*X.wop+(1-w)*Y.win,eta=Math.min(wA/(A-1),wB/(B-1));let penalty=0;
  if(w>0&&w<1){const z1=4*(1-w)*ms/(B*B*(A-1)**2),z2=4*w*ml/(A*A*(B-1)**2),z3=eta/(2*((A-1)*(B-1))**2);
   penalty=ttwo*ttwo*Math.max(4/((A*(B-1))**2/(w*ml)+(B*(A-1))**2/((1-w)*ms)),Math.min(z1,z2,z3));}
  const center=w*X.base+(1-w)*Y.base-eta*ttwo-penalty;
  for(const lambda of [0,.5,1]){const l=1-lambda,ca=lambda+l*(B-1),cb=lambda+l*(A-1),cla=lambda+l*(b-1),clb=lambda+l*(a-1);
   const c=Z*(ca*(4-6*R)+cb*(6*R-2))+6*l*zprod;
   const pa=9*lambda*lambda*(A-1)/wB,pb=9*lambda*lambda*(B-1)/wA;
   const P=w*X.own+(1-w)*Y.other+pa-3*clb,Q=w*X.other+(1-w)*Y.own+pb-3*cla;
   const C=pa+(1-w)*Y.curve+3*l,V=pb+w*X.curve+3*l;
   const left=score(P,C,zal,zah,alow,ahi),right=score(Q,V,zbl,zbh,blow,bhi);
   if(!Number.isFinite(left+right))throw Error("nonfinite quadratic");
   best=Math.min(best,center+c+left+right);
  }
 }return best;}
function split(q,i){const v=(q[i][0]+q[i][1])/2;return [q.map((p,j)=>j===i?[p[0],v]:p),q.map((p,j)=>j===i?[v,p[1]]:p)];}
const tokens=[];let nodes=0,maxDepth=0;
function visit(q,d){nodes++;maxDepth=Math.max(maxDepth,d);if(nodes>1200000||d>65)throw Error(JSON.stringify({nodes,d,q,v:upper(q)}));const v=upper(q);if(v< -1e-7){tokens.push(".");return;}
let best=Infinity,index=0;for(let i=0;i<5;i++){const [x,y]=split(q,i).map(upper).map(z=>Math.max(-1e4,z)),s=x+y+2*Math.max(x,y);if(s<best){best=s;index=i;}}tokens.push(String(index));for(const b of split(q,index))visit(b,d+1);}visit(root,0);return {path:tokens.join(''),nodes,maxDepth};}
function pack(code){let c=0,lookup=new Map(),nodes=[];function read(){let v=code[c++];if(v===".")return 0;let l=read(),r=read(),key=[v,l,r].join(',');if(!lookup.has(key)){nodes.push([Number(v),l,r]);lookup.set(key,nodes.length)}return lookup.get(key)}const root=read();if(c!==code.length)throw Error('extra tree data');let b=[];function varint(n){do{const m=Math.floor(n/128);b.push(n%128+(m?128:0));n=m;}while(n)}for(const [i,l,r]of nodes){varint(5*l+i);varint(r)}varint(root);const a='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let o=[];for(let i=0;i<b.length;i+=3){let x=b[i]*65536+(b[i+1]||0)*256+(b[i+2]||0);o.push(a[x>>>18],a[x>>>12&63],i+1<b.length?a[x>>>6&63]:'=',i+2<b.length?a[x&63]:'=')}return {root,unique:nodes.length,path:o.join('')}}
const slabs=[[3,25/8,6/5,19/10],[3,25/8,19/10,21/10],[25/8,13/4,6/5,19/10],[25/8,13/4,19/10,21/10]];for(const [al,au,bl,bu] of slabs){const r=discover([au,bu,al,bl],15,7,"mark");console.log(JSON.stringify({bounds:[al,au,bl,bu],nodes:r.nodes,depth:r.maxDepth,dictionary:pack(r.path)}));}
