// Recover a monomial two-torus parametrization from a rank-three angular section.
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>a/gcd(a,b)*b;
const det3=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
function independent(A){for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)for(let p=0;p<A[i].length;p++)for(let q=p+1;q<A[i].length;q++)for(let r=q+1;r<A[i].length;r++)if(det3(...[i,j,k].map(t=>[A[t][p],A[t][q],A[t][r]])))return [A[i],A[j],A[k]];throw Error('rank <3');}
const dot=(v,w)=>v.reduce((s,u,i)=>s+u*w[i],0),add=(v,w,k=1)=>v.map((t,i)=>t+k*w[i]),egcd=(a,b)=>{if(!b)return [Math.sign(a),0];const [x,y]=egcd(b,a%b);return [y,x-Math.trunc(a/b)*y];},mod=(a,h)=>(a%h+h)%h;
function torus(row){const rays=independent(row.rays),v=rays.map(r=>{let t=0;return [0,...row.word.map(j=>(t+=r.slice(0,j+1).reduce((a,b)=>a+b,0)))];}),n=v.map(t=>t.at(-1)),h=n.reduce(gcd),w=n.map(x=>x/h),M=[[1,0,0],[0,1,0],[0,0,1]];
 for(const [i,j] of [[0,1],[0,2]]){const a=dot(M[i],w),b=dot(M[j],w),g=gcd(a,b),[p,q]=egcd(a,b),u=M[i],v=M[j];M[i]=u.map((x,k)=>p*x+q*v[k]);M[j]=u.map((x,k)=>(-b*x+a*v[k])/g);}
 if(dot(M[0],w)!==1||dot(M[1],w)||dot(M[2],w)||Math.abs(det3(...M))!==1)throw Error('bad unimodular map');
 let P=Array.from({length:6},(_,i)=>{const e=v.map(p=>p[i]);return [dot(M[1],e),dot(M[2],e),mod(dot(M[0],e),h)];});
 // Independently reduce the two exponent vectors by a unimodular shear before enumerating chords.
 const size=p=>{const a=p.map(t=>t[0]),b=p.map(t=>t[1]);return (1+Math.max(...a)-Math.min(...a))*(1+Math.max(...b)-Math.min(...b));};
 for(;;){let best=P;for(let d=0;d<2;d++)for(let k=-60;k<=60;k++){const q=P.map(([a,b,j])=>d?[a,b+k*a,j]:[a+k*b,b,j]);if(size(q)<size(best))best=q;}if(best===P)break;P=best;}
 const zz=new Map();for(let i=0;i<6;i++)for(let j=0;j<i;j++){const q=P[i].map((x,k)=>x-P[j][k]),v=[q[0],q[1],mod(q[2],h)],w=[-q[0],-q[1],mod(-q[2],h)],l=(v.join()<w.join()?v:w);zz.set(l.join(),l);}
 if(zz.size!==row.classes)throw Error('chord class mismatch');return {h,P,H:[...zz.values()]};}

module.exports={torus};
