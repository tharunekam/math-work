// Exact cyclotomic and modular certificate for two independent unknown squares.
// See TWO-INDEPENDENT-SQUARES-CIRCULAR-CORES.md.
const p=8191;const m=x=>((x%p)+p)%p, inv=x=>{let y=1,k=p-2;while(k){if(k%2)y=m(y*x);x=m(x*x);k>>=1;}return y;};
const tr=P=>{while(P.length&&!P.at(-1))P.pop();return P;},plus=(P,Q,s=1)=>tr(Array.from({length:Math.max(P.length,Q.length)},(_,i)=>m((P[i]||0)+s*(Q[i]||0)))),mul=(P,Q)=>{const A=Array(P.length+Q.length).fill(0);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)A[i+j]=m(A[i+j]+P[i]*Q[j]);return tr(A);};
const mon=P=>P.length?P.map(x=>m(x*inv(P.at(-1)))):[], div=(P,Q)=>{if(!Q.length)throw Error('zero div');P=P.slice();const d=inv(Q.at(-1)),res=[];while(P.length>=Q.length){const k=P.length-Q.length,c=m(P.at(-1)*d);res[k]=c;for(let j=0;j<Q.length;j++)P[k+j]=m(P[k+j]-c*Q[j]);tr(P);}return [res,P];},gcd=(P,Q)=>Q.length?gcd(Q,div(P,Q)[1]):mon(P),lcm=(P,Q)=>mon(mul(div(P,gcd(P,Q))[0],Q));
const mir=([a,b,c,d,e,f])=>[c,b,a,e,d,f];function curves(H,R){const A=[],put=(...z)=>A.push(z.map(m)),uni=(a,b,c)=>{put(a,0,0,b,0,c);put(0,0,a,0,b,c);};uni(0,1,-3*R);for(const a of H)uni(1,-4*R,R*a);for(let i=0;i<H.length;i++)for(let j=i;j<H.length;j++){const a=H[i],b=H[j];if(a===b)uni(0,R,a*a-4*R*a);else uni(R,a*b-2*R*(a+b),R*(a-b)**2);}put(1,0,0,-4*R,R,0);put(0,0,1,R,-4*R,0);for(const a of H)put(R,a-2*R,R,-2*R*a,-2*R*a,R*a*a);return A;}
function syl(X,Y){const [a,b,c,d,e,f]=X,[g,h,i,j,k,l]=Y,A=tr([c]),B=tr([e,b]),C=tr([f,d,a]),D=tr([i]),E=tr([k,h]),F=tr([l,j,g]);let n=A.length?2:B.length?1:0,dg=D.length?2:E.length?1:0;if(!n&&!dg)return gcd(C,F);if(!n)return C;if(!dg)return F;const v=plus(mul(A,F),mul(D,C),-1),u=plus(mul(A,E),mul(D,B),-1),w=plus(mul(B,F),mul(E,C),-1);return mon(!A.length&&!D.length?w:plus(mul(v,v),mul(u,w),-1));}
function sat(P,forbidden){if(!P.length)return [];for(const z of forbidden){const q=[m(-z),1];while(P.length>1){const [v,r]=div(P,q);if(r.length)break;P=v;}}return P;}
function cut(F,S,C){let out=[1];for(const G of C){const re=syl(F,G);if(!re.length)return S;const a=gcd(re,S);out=lcm(out,a);if(out.length>=S.length)return S;}return out;}
// Coefficients in the monogenic ring Z[T]/f(T), represented in the power basis.
function ring(mv){const f=({13:[-1,3,6,-4,-5,1,1],14:[1,-2,-1,1],15:[1,4,-4,-1,1]})[mv].map(BigInt),btr=A=>{while(A.length&&A.at(-1)===0n)A.pop();return A;};
 const z=[],Z=k=>k?[BigInt(k)]:[],K=(a,k)=>k?btr(a.map(x=>x*BigInt(k))):[],add=(a,b,s=1)=>btr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+BigInt(s)*(b[i]||0n))),times=(a,b)=>{if(!a.length||!b.length)return [];if(a.length===1)return K(b,a[0]);if(b.length===1)return K(a,b[0]);const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];while(r.length>=f.length){const q=r.pop(),d=r.length-f.length+1;for(let i=0;i+1<f.length;i++)r[d+i]-=q*f[i];}return btr(r);},varT=[0n,1n],val=(a,t)=>a.reduceRight((v,c)=>m(v*t+Number(c%BigInt(p))),0);
 let x=Z(2),y=varT;const H=[];for(let i=1;i<=Math.floor(mv/2);i++){H.push(add(Z(2),y,-1));[x,y]=[y,add(times(y,varT),x,-1)];}if(mv===13)H.push(Z(1));
 const evalf=t=>val(f,t),t=Array.from({length:p},(_,i)=>i).find(x=>!evalf(x));if(t===undefined)throw Error('prime ideal');
 function cv(R){const C=[],uni=(a,b,c)=>C.push([a,z,z,b,z,c],[z,z,a,z,b,c]);uni(z,Z(1),K(R,-3));for(const a of H)uni(Z(1),K(R,-4),times(R,a));
 for(let i=0;i<H.length;i++)for(let j=i;j<H.length;j++){const a=H[i],b=H[j],B=add(times(a,b),K(times(R,add(a,b)),2),-1);if(i===j)uni(z,R,B);else{const v=add(a,b,-1);uni(R,B,times(R,times(v,v)));}}
 C.push([Z(1),z,z,K(R,-4),R,z],[z,z,Z(1),R,K(R,-4),z]);for(const a of H){const c=K(times(R,a),-2);C.push([R,add(a,K(R,2),-1),R,c,c,times(R,times(a,a))]);}return C;}
 const pt=P=>{while(P.length&&!P.at(-1).length)P.pop();return P;},pp=(a,b,s=1)=>pt(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||z,b[i]||z,s))),pm=(a,b)=>{const r=Array.from({length:a.length+b.length},()=>z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],times(a[i],b[j]));return pt(r);};
 function sy(X,Y){const [a,b,c,d,e,f]=X,[g,h,i,j,k,l]=Y,A=pt([c]),B=pt([e,b]),C=pt([f,d,a]),D=pt([i]),E=pt([k,h]),F=pt([l,j,g]);const n=A.length?2:B.length?1:0,dg=D.length?2:E.length?1:0;if(!n)return C;if(!dg)return F;
 const v=pp(pm(A,F),pm(D,C),-1),u=pp(pm(A,E),pm(D,B),-1),w=pp(pm(B,F),pm(E,C),-1);return !A.length&&!D.length?w:pp(pm(v,v),pm(u,w),-1);}
 const vmod=P=>tr(P.map(a=>val(a,t)));
 function satExact(P,F){for(const [a,amod] of F){while(P.length>1&&vmod(P).reduceRight((r,c)=>m(r*amod+c),0)===0){const Q=Array(P.length-1);let v=P.at(-1);for(let i=P.length-2;i>=0;i--){Q[i]=v;v=add(P[i],times(v,a));}if(v.length)break;P=Q;}}return P;}
 return {H,cv,sy,t,val,vmod,satExact};}
function physical(mv){const {H,cv,sy,t,val,vmod,satExact}=ring(mv),h=H.map(a=>val(a,t)),f=[[[],0],...H.map((a,i)=>[a,h[i]])];
 if(new Set(h).size!==7||h.includes(0))throw Error('base levels collide');
 const rs=[0,1,2,3,4],A=cv(H[0]),B=cv(H[1]),Cs=rs.map(i=>curves(h,h[i]));
 for(const r of rs)for(const a of h)for(const b of h)for(const c of h){if(m(h[r]*m(2*(a*b+b*c+c*a)-a*a-b*b-c*c)-m(a*b)*c)===0)throw Error('old pin');}
 const N=Array(5).fill(0);let systems=0,eliminants=0,finished=0;
 function red(F,G){let U=sy(F,G);if(!U.length)throw Error('shared component');U=satExact(U,f);const P=vmod(U);if(P.length!==U.length)throw Error('nonunit leading coefficient');eliminants++;return mon(P);}
 const memo=new Map();
 function proj(i,j,k,reflect,V){if(V.length<2)return V;const key=[i,j,k,reflect].join();let projections=memo.get(key);if(!projections){const refl=q=>reflect?mir(q):q;const F=refl(Cs[i][j]);projections=Cs[k].map(G=>syl(F,refl(G)));memo.set(key,projections);}
 let out=[1];for(const re of projections){if(!re.length)return V;out=lcm(out,gcd(re,V));if(out.length>=V.length)return V;}return out;}
 for(const [i,F] of A.entries())for(const [j,G] of B.entries()){systems++;let U=red(F,G),V=red(mir(F),mir(G));if(U.length<2||V.length<2){finished++;continue;}N[1]++;
 for(let k=2;k<rs.length&&U.length>1&&V.length>1;k++){U=proj(1,j,k,false,proj(0,i,k,false,U));V=proj(1,j,k,true,proj(0,i,k,true,V));if(U.length>1&&V.length>1)N[k]++;}
 if(U.length>1&&V.length>1)throw Error('surviving residue solutions');}
 return {polygon:mv,prime:p,cyclotomicRoot:t,oldLevels:h,requiredSpokeSteps:rs.map(i=>i+1),curvesPerInitialRadius:A.length,systems,integralProjectionPolynomials:eliminants,initiallyExcluded:finished,survivorsAfterTwoThroughFive:N.slice(1)};}
for(let d=2;d*d<=p;d++)if(p%d===0)throw Error('nonprime');
const result=[13,14,15].map(physical);console.log(JSON.stringify(result,null,2));