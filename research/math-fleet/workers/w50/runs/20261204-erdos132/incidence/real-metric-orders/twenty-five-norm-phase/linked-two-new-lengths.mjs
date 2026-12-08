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
 ...[13,14,15].map(m=>({id:'R'+m+(m===13?'+center':''),...circ(m,m===13,primeUsed),selected:[0,1]}))];
function linked(P,R,ks,p){
 const mod=x=>(x%p+p)%p, trim=a=>{a=a.map(mod);while(a.length&&!a.at(-1))a.pop();return a;};
 const add=(a,b,w=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+w*(b[i]||0)));
 const mul=(a,b)=>{if(!a.length||!b.length)return [];const c=new Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return trim(c);};
 const all=P.map(v=>[v]).concat(ks.map(v=>[0,v]));
 let F=[1];for(let i=0;i<all.length;i++)for(let j=i;j<all.length;j++)for(let k=Math.max(j,P.length);k<all.length;k++){
 const a=all[i],b=all[j],c=all[k],cross=add(add(mul(a,b),mul(a,c)),mul(b,c)),sq=add(add(mul(a,a),mul(b,b)),mul(c,c));
 let eq=add(mul([R],add(add(cross,cross),sq,-1)),mul(mul(a,b),c),-1);if(!eq.length)return [];
 // The exact q-adic exponent at zero is known over characteristic zero.
 const old=(i<P.length?1:0)+(j<P.length?1:0)+(k<P.length?1:0);
 const ord=old===0?2:old===2&&i===j?1:0;
 for(let t=0;t<ord;t++)if(eq.shift()!==0)throw Error('wrong exact q-exponent');
 if(!eq.length||!eq[0])throw Error('unlucky specialization at q=0');
 F=mul(F,eq);
 }return F;
}
const result=[];
for(const {id,P,t,selected:[i,j]} of input){
 if(!hthin(P,P[i],primeUsed)||!hthin(P,P[j],primeUsed))throw Error('base radius');
 const [f,g]=[P[i],P[j]].map(R=>linked(P,R,[1,3],primeUsed)),h=field(primeUsed)(f,g);
 const expected=id==='triangular+16'?[1806,1]:[1];
 if(JSON.stringify(h)!==JSON.stringify(expected))throw Error('unexpected linked roots');
 result.push({id,root:t,degrees:[f.length-1,g.length-1],gcd:h});
}
// Certify q=128/9 is an actual common root by the two chord triples, and check
// every possible chord triple for the substitute nonmaximal target 16.
// All squared values here are multiplied by nine, hence integer.
const scaled=[9,27,36,63,81,108,117,144,128,384];
function triples(R){const a=[];for(let i=0;i<scaled.length;i++)for(let j=i;j<scaled.length;j++)for(let k=j;k<scaled.length;k++){const u=scaled[i],v=scaled[j],w=scaled[k];if(R*(2*u*v+2*v*w+2*w*u-u*u-v*v-w*w)===u*v*w)a.push([u,v,w]);}return a;}
const exceptional=[81,108,144].map(R=>({radiusSqScaled:R,triples:triples(R)}));
if(JSON.stringify(exceptional.map(x=>x.triples))!==JSON.stringify([[[36,36,128]],[[144,144,384]],[]]))throw Error('exceptional witness');
console.log(JSON.stringify({prime:primeUsed,result,exceptional},null,2));
