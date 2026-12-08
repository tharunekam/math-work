"use strict";
const prime=65521,modp=x=>(x%prime+prime)%prime,inv=new Int32Array(prime);inv[1]=1;for(let i=2;i<prime;i++)inv[i]=modp(-Math.floor(prime/i)*inv[prime%i]);for(let i=1;i<prime;i++)if(modp(i*inv[i])!==1)throw Error('invalid prime');
const pow=(x,n)=>{if(n<0)return pow(inv[x],-n);let v=1;while(n){if(n%2)v=modp(v*x);x=modp(x*x);n=Math.floor(n/2);}return v;};
const primitive=Array.from({length:prime-2},(_,i)=>i+2).find(x=>[2,3,5,7,13].every(t=>pow(x,(prime-1)/t)!==1));if(!primitive)throw Error('primitive generator');
const ofroot=(j,n)=>{if((prime-1)%n)throw Error('prime must split auxiliary torsion');return pow(primitive,(prime-1)/n*j);};
const gg=(a,b)=>b?gg(b,a%b):Math.abs(a),intBez=(a,b)=>{if(!b)return [Math.sign(a),0];const [x,y]=intBez(b,a%b);return [y,x-Math.trunc(a/b)*y];},md=(a,b)=>(a%b+b)%b;
const trim=P=>{while(P.length&&!P.at(-1))P.pop();return P;},mon=P=>P.length?P.map(a=>modp(a*inv[P.at(-1)])):[],pp=(P,Q,s=1)=>trim(Array.from({length:Math.max(P.length,Q.length)},(_,i)=>modp((P[i]||0)+s*(Q[i]||0))));
function pm(P,Q){const A=Array(P.length+Q.length).fill(0);for(let i=0;i<P.length;i++)if(P[i])for(let j=0;j<Q.length;j++)if(Q[j])A[i+j]=modp(A[i+j]+P[i]*Q[j]);return trim(A);}
function pd(P,Q){P=P.slice();const r=Array(Math.max(0,P.length-Q.length+1)).fill(0),iv=inv[Q.at(-1)];while(P.length>=Q.length){const k=P.length-Q.length,c=modp(P.at(-1)*iv);r[k]=c;for(let i=0;i<Q.length;i++)P[i+k]=modp(P[i+k]-c*Q[i]);trim(P);}return [r,P];}
const pg=(P,Q)=>Q.length?pg(Q,pd(P,Q)[1]):mon(P),pl=(P,Q)=>mon(pm(pd(P,pg(P,Q))[0],Q));
const PH=new Map();function cyclo(n){if(PH.has(n))return PH.get(n);let P=Array(n+1).fill(0);P[n]=1;P[0]=-1;for(let d=1;d<n;d++)if(n%d===0){const f=cyclo(d),out=Array(P.length-f.length+1).fill(0);for(let j=out.length-1;j>=0;j--){const c=P[j+f.length-1];out[j]=c;for(let i=0;i<f.length;i++)P[i+j]-=c*f[i];}if(P.some(Boolean))throw Error('cyclotomic division');P=out;}PH.set(n,P);return P;}
function torsionZero(coeff,n){const f=cyclo(n),z=Array(n).fill(0n);for(const [e,c] of coeff)z[md(e,n)]+=c;for(let i=z.length-1;i>=f.length-1;i--)if(z[i]){const t=z[i];for(let j=0;j<f.length;j++)z[i-f.length+1+j]-=t*BigInt(f[j]);}return z.every(t=>!t);}
const BASE=128,enc=(x,y,j)=>(x+32)*BASE*8+(y+32)*8+j,dec=z=>[Math.floor(z/(8*BASE))-32,Math.floor(z/8)%BASE-32,z%8];
function bank(chart){const {h,H}=chart;if(![1,2,4].includes(h))throw Error('unexpected torsion order');
 function addM(A,x,y,j,c){j=md(j,h);if(h>=2&&j>=h/2){j-=h/2;c=-c;}const k=enc(x,y,j),v=(A.get(k)||0)+c;if(v)A.set(k,v);else A.delete(k);}
 const merge=(A,B,c=1)=>{const n=new Map(A);for(const [k,b] of B)addM(n,...dec(k),c*b);return n;},mult=(A,B)=>{const n=new Map();for(const [k,a] of A){const [x,y,j]=dec(k);for(const [l,b] of B){const [u,v,k]=dec(l);addM(n,x+u,y+v,j+k,a*b);}}return n;};
 const L=H.map(([x,y,j])=>{const p=new Map();addM(p,0,0,0,2);addM(p,x,y,j,-1);addM(p,-x,-y,-j,-1);return p;});
 const mul2=(a,b)=>mult(L[a],L[b]),M=L.map((u,i)=>L.map((v,j)=>mul2(i,j)));const G=H.map((u,R)=>{const polys=[];for(let a=0;a<L.length;a++)for(let b=a;b<L.length;b++)for(let c=b;c<L.length;c++){
 let F;if(a===b&&b===c){F=merge(L[a],L[R],-3);}
 else if([a,b,c].includes(R)){const rest=[a,b,c];rest.splice(rest.indexOf(R),1);const [s,t]=rest;if(rest.includes(R))F=merge(L[s===R?t:s],L[R],-3);else F=merge(merge(merge(merge(merge(M[R][R],M[R][s],-2),M[R][t],-2),M[s][s]),M[s][t],-1),M[t][t]);}
 else if(a===b||b===c){const i=a===b?a:b,j=a===b?c:a;F=merge(merge(M[R][j],M[i][i]),M[R][i],-4);}
 else{const D=merge(merge(merge(merge(merge(M[a][a],M[b][b]),M[c][c]),M[a][b],-2),M[b][c],-2),M[a][c],-2);F=merge(mult(L[R],D),mult(M[a][b],L[c]));}
 const terms=[...F].map(([k,q])=>[...dec(k),q]);polys.push(terms);}
 return polys;});
 const comps=new Map();const put=(x,y,j)=>{const g=gg(x,y);if(!g)return;x/=g;y/=g;if(x<0||x===0&&y<0){x=-x;y=-y;j=-j;}
 const [p,q]=intBez(x,y);if(x*p+y*q!==1)throw Error('bezout');for(let k=0;k<g;k++){const n=h*g,z=md(-j+h*k,n),a=gg(n,z),order=n/a,kp=z/a;const key=[x,y,kp,order].join();comps.set(key,{x,y,p,q,kp,order});}};
 for(let i=0;i<H.length;i++){const a=H[i];put(...a);for(let j=0;j<i;j++)for(const sig of [-1,1])put(...a.map((t,k)=>t+sig*H[j][k]));}
 return {G,comps:[...comps.values()],L,M,merge,mult,addM};}
function multiplicity(F,c,h){const {x,y,p,q,kp,order}=c,n=h*order/gg(h,order),groups=new Map();for(const [u,v,j,a] of F){const alpha=u*p+v*q,beta=-u*y+v*x,phase=alpha*kp*(n/order)+j*(n/h);if(!groups.has(beta))groups.set(beta,[]);groups.get(beta).push([alpha,phase,a]);}
 let mult=0;for(;;){let all=true;for(const rows of groups.values()){if(!torsionZero(rows.map(([b,k,v])=>[k,BigInt(v)*(BigInt(b)**BigInt(mult))]),n)){all=false;break;}}if(!all)return mult;if(++mult>60)throw Error('multiplicity overflow');}}
function specialize(F,s,swap,h){if(!F.length)return [];const ix=swap?0:1,iy=1-ix,lo=Math.min(...F.map(q=>q[iy])),hi=Math.max(...F.map(q=>q[iy])),v=Array(hi-lo+1).fill(0);for(const a of F)v[a[iy]-lo]=modp(v[a[iy]-lo]+a[3]*modp(ofroot(a[2],h)*pow(s,a[ix])));if(!v[0]||!v.at(-1))throw Error('bad specialization degree');return v;}
function rootCut(P,G){let out=[1];for(const q of G){if(!q.length)return P;const g=pg(P,q);out=pl(out,g);if(out.length>=P.length)return P;}return out;}
function scan(chart,s,swap,anchors=[0,1]){const {G,comps}=bank(chart),h=chart.h,S=G.map(g=>g.map(F=>specialize(F,s,swap,h)));let Fcount=0,factors=0,systems=0;const unresolved=[];
 for(const a of anchors)for(let i=0;i<G[a].length;i++){const F=G[a][i];if(!F.length)throw Error('generic anchor relation');let p=S[a][i];Fcount++;
 for(const c of comps){const u=swap?c.x:c.y,v=swap?c.y:c.x;if(!v)continue;const w=modp(ofroot(c.kp,c.order)*inv[pow(s,u)]);const D=Array(Math.abs(v)+1).fill(0);D[0]=modp(-(v>0?w:inv[w]));D[D.length-1]=1;if(pg(p,D).length===1)continue;
 const count=multiplicity(F,c,h);for(let j=0;j<count;j++){const [quo,r]=pd(p,D);if(r.length)throw Error('unattested torsion division');p=quo;factors++;}}
 if(p.length<2)continue;let all=mon(p),one=mon(p);for(let j=0;j<G.length&&one.length>1;j++)if(j!==a){systems++;const A=rootCut(all,S[j]),O=rootCut(one,S[j]);one=pl(O,all);all=A;}
 if(one.length>1)unresolved.push({anchor:a,word:i,degree:one.length-1});}
 return {Fcount,factors,systems,unresolved};}

module.exports={bank,scan,multiplicity,specialize,rootCut,pg,pl,pd,pm,pp,mon,modp,inv,pow,ofroot,dec,cyclo,gg};
