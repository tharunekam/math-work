// Signed exact one-unknown length certificate for all four physical 14-site seven-colour palettes.
// Products are in F_p[q]. Only factors q from the original real Heron equations are canceled.
function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}const hmod=(x,p)=>(x%p+p)%p;
function liftRoots(P,R,p){
 const mod=x=>hmod(x,p), tr=a=>{a=a.map(mod);while(a.length&&!a.at(-1))a.pop();return a;};
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j]);return tr(r);};
 const polys=[[mod(-3*R),1]];
 for(const a of P)polys.push([mod(R*a),mod(-4*R),1]);
 for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++){const a=P[i],b=P[j],B=mod(a*b-2*R*(a+b));polys.push(a===b?[B,R]:[mod(mod(R*(a-b))*(a-b)),B,R]);}
 return polys.reduce((h,v)=>mul(h,v),[1]);
}
function field(p){const mod=x=>hmod(x,p),tr=a=>{a=a.map(mod);while(a.length&&!a.at(-1))a.pop();return a;};
 const inv=x=>{let q=p-2,u=1;while(q){if(q%2)u=mod(u*x);x=mod(x*x);q=Math.floor(q/2);}return u;};
 const rem=(a,b)=>{a=tr(a);const i=inv(b.at(-1));while(a.length>=b.length){const n=a.length-b.length,q=mod(a.at(-1)*i);for(let j=0;j<b.length;j++)a[n+j]-=q*b[j];a=tr(a);}return a;};
 return (a,b)=>{while(b.length){const t=rem(a,b);a=b;b=t;}const i=inv(a.at(-1));return a.map(q=>mod(q*i));};
}
function hthin(P,R,p){const mod=x=>hmod(x,p);return P.every(a=>P.every(b=>P.every(c=>mod(R*mod(2*(a*b+b*c+c*a)-a*a-b*b-c*c)-mod(a*b)*c)!==0)));}
function circ(m,center,p){const mod=x=>hmod(x,p),poly={7:[-1,-2,1,1],8:[-2,0,1],9:[1,-3,0,1],10:[-1,-1,1],11:[1,3,-3,-4,1,1],12:[-3,0,1],13:[-1,3,6,-4,-5,1,1],14:[1,-2,-1,1],15:[1,4,-4,-1,1]}[m];const x=Array.from({length:p},(_,i)=>i).find(x=>poly.reduceRight((a,c)=>mod(a*x+c),0)===0);if(x===undefined)return null;let s=2,t=x;const out=[];for(let i=1;i<=Math.floor(m/2);i++){out.push(mod(2-t));[s,t]=[t,mod(t*x-s)];}if(center&&!out.includes(1))out.push(1);return {t:x,P:out};}
const primeUsed=8191;
if(!prime(primeUsed))throw Error('modulus');
const input=[{id:'triangular',P:[1,3,4,7,9,12,13],selected:[4,5]},
 ...[16,19,21].map(v=>({id:'triangular+'+v,P:[1,3,4,7,9,12,13,v],selected:[4,5]})),
 ...[19,21].map(v=>({id:'triangular+16+'+v,P:[1,3,4,7,9,12,13,16,v],selected:[4,5]})),
 ...[13,14,15].map(m=>({id:'R'+m+(m===13?'+center':''),...circ(m,m===13,primeUsed),selected:[0,1]}))];
const report=[];
for(const {id,P,t,selected:[i,j]} of input){
 if(new Set(P).size!==P.length||P.includes(0))throw Error('spectrum');
 const R=P[i],S=P[j];
 if(!hthin(P,R,primeUsed)||!hthin(P,S,primeUsed))throw Error('three-spoke without unknown');
 const f=liftRoots(P,R,primeUsed),g=liftRoots(P,S,primeUsed),h=field(primeUsed)(f,g);
 if(h.length!==1||h[0]!==1)throw Error('shared root in one-unknown certificate');
 report.push({id,cyclotomicRoot:t,paletteResidues:P,selected:[i,j],degrees:[f.length-1,g.length-1],gcd:h});
}
console.log(JSON.stringify({prime:primeUsed,report},null,2));
