function pairPolynomial() {
 const scalar=x=>[BigInt(x)], R=[0n,1n],L=[1n,1n],J=[-1n,1n];
 function trim(a){while(a.length&&!a.at(-1))a.pop();return a}
 const add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));
 const scale=(p,c)=>trim(p.map(x=>x*BigInt(c)));
 function mul(p,q){if(!p.length||!q.length)return [];const s=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)s[i+j]+=p[i]*q[j];return trim(s)}
 const sub=(p,q)=>add(p,scale(q,-1));
 function ed(e,f){const a=Array.from({length:Math.max(e.length,f.length)},(_,i)=>add(e[i]??[],f[i]??[]));while(a.length&&!a.at(-1).length)a.pop();return a}
 const es=(e,p)=>e.map(x=>mul(x,p));
 function em(e,f){const s=Array.from({length:e.length+f.length-1},()=>[]);for(let i=0;i<e.length;i++)for(let j=0;j<f.length;j++)s[i+j]=add(s[i+j],mul(e[i],f[j]));return s}
 function exact(p,q){if(!q.length)throw Error('zero polynomial');const s=[],n=q.length-1;while(p.length>=q.length){const off=p.length-q.length,l=p.at(-1);if(l%q[n])throw Error('inexact lead');const c=l/q[n];s[off]=c;for(let j=0;j<=n;j++)p[j+off]-=c*q[j];trim(p)}if(p.length)throw Error('inexact division');return trim(Array.from(s,x=>x??0n))}
 function res(e,f){const m=e.length-1,n=f.length-1,N=m+n;if(m<0||n<0)return [];if(m===0||n===0){let p=scalar(1);for(let k=0;k<(m||n);k++)p=mul(p,m===0?e[0]:f[0]);return p}const t=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i<n?e[j-i]??[]:f[j-i+n]??[]));let prev=scalar(1);for(let i=0;i<N-1;i++){if(!t[i][i].length){let k=i+1;while(k<N&&!t[k][i].length)k++;if(k===N)return [];[t[i],t[k]]=[t[k],t[i]]}const u=t[i][i];for(let a=i+1;a<N;a++)for(let b=i+1;b<N;b++)t[a][b]=exact(sub(mul(t[a][b],u),mul(t[a][i],t[i][b])),prev);prev=u}return t[N-1][N-1]}
 const dlist=[[scalar(1),scalar(1)],[L,scalar(2)],[mul(R,R),scalar(1)],[mul(L,L),scale(R,4)],[mul(R,L),scalar(2)]];
 function pair(i,j){const [a,b]=dlist[i],[c,s]=dlist[j],T=mul(b,mul(L,L)),H0=[mul(a,mul(L,L)),sub(scale(T,2),scale(mul(a,L),4)),sub(scale(a,4),scale(mul(b,L),2))],H1=[[],scale(mul(J,mul(a,L)),2),mul(J,sub(mul(b,L),scale(a,4)))],H2=[[],[],mul(a,mul(J,J))],g=ed(es(H0,s),[scale(mul(c,T),-1)]),g2=em(g,g),s2T=mul(mul(s,s),T);let e=ed(ed(es(H1,scale(s2T,4)),es(g2,scalar(-1))),es(g,scale(mul(c,T),-4))),f=ed(es(H2,scale(mul(s,s2T),4)),es(g2,scale(c,-1)));while(e.length&&!e[0].length)e.shift();while(f.length&&!f[0].length)f.shift();let h=res(e,f);return h}
 return {pair,add,sub,scale,mul,exact,scalar,res,ed,es,em};
}

function ratCands(pp){function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b!==0n)[a,b]=[b,a%b];return a}
 let h=pp.map(BigInt);if(!h.length)return null;const n=h.length-1;h=h.map((v,i)=>v*2n**BigInt(n-i));let cont=h.reduce(gcd,0n);h=h.map(t=>t/cont);let zero=0;while(h.length>1&&!h[0]){zero++;h.shift()}
 let v=h[0]<0n?-h[0]:h[0],divs=[1n],factors=[];for(let p=2n;p*p<=v;p+=(p===2n?1n:2n)){if(v%p)continue;let a=0,y=1n,extra=[];while(v%p===0n){a++;v/=p;y*=p;extra.push(...divs.map(t=>t*y))}factors.push([String(p),a]);divs.push(...extra)}if(v>1n){factors.push([String(v),1]);divs.push(...divs.map(x=>x*v))}let roots=divs.filter(x=>x>2n&&h.reduceRight((v,c)=>v*x+c,0n)===0n);return {degree:n,zero,factors,divisors:divs.length,roots:roots.map(String)}}

function tripleScan(){
 const {add,sub,scale,mul,scalar}=pairPolynomial();const R=[0n,1n],L=[1n,1n],J=[-1n,1n],one=scalar(1),zero=[];
 const A=[[one,one],[L,scalar(2)],[mul(R,R),one],[mul(L,L),scale(R,4)],[mul(R,L),scalar(2)]],B=[[one,one],[L,scalar(2)],[mul(R,R),one],[scale(J,-1),scalar(2)],[scale(R,-1),scalar(2)]];
 function choices(xs,n){if(!n)return [[]];return xs.flatMap((x,i)=>choices(xs.slice(i+1),n-1).map(z=>[x,...z]))}
 function height(xs,inds){let t=one,v=[one];for(const i of inds){const [n,d]=xs[i];t=mul(t,d);let w=Array(v.length+1);for(let j=0;j<w.length;j++)w[j]=add(mul(v[j]??[],d),mul(v[j-1]??[],n));v=w}return [t,...v.slice(1)]}
 function transform(h,dir){let [den,x,y,z=[]]=h; // A=(J*B-2)/L ; B=(L*A+2)/J
 const [m,n,o]=dir==='AB'?[L,J,scalar(-2)]:[J,L,scalar(2)],sm=mul(m,m);return [mul(den,sm),add(add(mul(sm,x),mul(mul(m,o),y)),mul(mul(o,o),z)),mul(n,add(mul(m,y),scale(mul(o,z),2))),mul(mul(n,n),z)]}
 function match(h,x,type,ind){let [T,H0,H1,H2=[]]=h;if(type==='m'){const n=height(x,ind);return [0,1,2].map(k=>sub(mul(h[1+k]??[],n[0]),mul(n[1+k]??[],T)))}const [c,s]=x[ind[0]],g=sub(mul(s,H0),mul(c,T)),g2=mul(g,g),s2T=mul(mul(s,s),T);
 if(type==='one')return [sub(sub(scale(mul(s2T,H1),4),g2),scale(mul(mul(c,T),g),4)),sub(scale(mul(mul(s,s2T),H2),4),mul(c,g2))];
 if(type==='sq')return [sub(scale(mul(T,H1),4),mul(H0,H0))];throw Error('type')
 }
 const rows=[],gen=[],rat=[];let total=0,linear=0;const set=[0,1,2,3,4];for(let k of [2,3])for(let dir of ['AB','BA']){
 const [xs,ys]=dir==='AB'?[A,B]:[B,A];for(const inds of choices(set,k)){
 const ht=height(xs,inds);if(dir==='BA' && inds.filter(i=>i>=3).length%2)continue;
 const h=transform(ht,dir);
 const targets=k===3?[...set.filter(i=>dir==='BA'||i<3).map(i=>['one',[i]]),...(dir==='AB'?choices(set,k).filter(v=>v.filter(i=>i>=3).length%2===0).map(v=>['m',v]):[])]:[['sq',[0]],...(dir==='AB'?choices(set,k).filter(v=>v.filter(i=>i>=3).length%2===0).map(v=>['m',v]):[])];
 for(const [type,idx] of targets){total++;if(k===2)linear++;const w=match(h,ys,type,idx),a=w.find(t=>t.length),tag=[k,dir,inds.join(''),type,idx.join('')].join('-');if(!a){gen.push(tag);continue}const sol=ratCands(a.map(String));for(const v of sol.roots){let X=BigInt(v);if(w.every(t=>t.reduce((s,c,i)=>s+c*X**BigInt(i)*2n**BigInt(t.length-1-i),0n)===0n))rat.push([tag,v])}
 rows.push([tag,a.length-1,sol.divisors]);
 }
 }}
 return {total,linear,ordinary:rows.length,gen,rat,maxDegree:Math.max(...rows.map(a=>a[1])),rationalChecks:rows.reduce((s,a)=>s+a[2],0)};
}

function independentPairAudit(operations) {
 const prime=1009, mod=n=>(n%prime+prime)%prime;
 const pow=(n,k)=>{let a=1;while(k){if(k%2)a=mod(a*n);n=mod(n*n);k=Math.floor(k/2)}return a};
 const inv=n=>pow(n,prime-2),div=(a,b)=>mod(a*inv(b));const val=(p,t)=>p.reduceRight((a,n)=>mod(a*t+Number(n%1009n)),0);
 function interp5(fn){const a=Array(5).fill(0);for(let t=0;t<5;t++){let u=[fn(t)];for(let k=0;k<5;k++)if(k!==t){const out=Array(u.length+1).fill(0),mult=inv(mod(t-k));for(let j=0;j<u.length;j++){out[j]=mod(out[j]-k*u[j]*mult);out[j+1]=mod(out[j+1]+u[j]*mult)}u=out}for(let j=0;j<5;j++)a[j]=mod(a[j]+u[j])}return a}
 const strip=a=>{while(a.length&&!a[0])a.shift();while(a.length&&!a.at(-1))a.pop();return a};
 function det(a){let answer=1;for(let k=0;k<a.length;k++){let i=k;while(i<a.length&&!a[i][k])i++;if(i===a.length)return 0;if(i!==k){[a[k],a[i]]=[a[i],a[k]];answer=mod(-answer)}const d=a[k][k];answer=mod(answer*d);for(let row=k+1;row<a.length;row++){const m=div(a[row][k],d);for(let col=k;col<a.length;col++)a[row][col]=mod(a[row][col]-m*a[k][col])}}return answer}
 let count=0;
 for(let i=0;i<5;i++)for(let j=0;j<3;j++){
 if(i===0&&j===0)continue;const result=operations.pair(i,j);let generic=null;
 for(let r=13;r<=60;r++){const expected=val(result,r);if(!expected)continue;const L=r+1, M=r-1, ds=[[1,1],[L,2],[r*r,1],[L*L,4*r],[r*L,2]], [a,b]=ds[i],[c,s]=ds[j],d=div(a,b),d2=div(c,s), T=mod(b*L*L);
 const coeff=(k,e)=>{const x=2*e+d,y=mod(e*e+2*d*e),z=mod(d*e*e),A0=div(-2,L),step=div(M,L),h0=mod(x+y*A0+z*mod(A0*A0)),h1=mod(step*mod(y+2*A0*z)),h2=mod(mod(step*step)*z),ep=div(h0-d2,2);const scale=mod(4*mod(s*s)*mod(T*T));return k===1?mod(scale*mod(h1-ep*ep-2*d2*ep)):mod(mod(scale*s)*mod(h2-d2*mod(ep*ep)))};
 const e=strip(interp5(x=>coeff(1,x))),f=strip(interp5(x=>coeff(2,x))),m=e.length-1,n=f.length-1;
 if(generic===null)generic=[m,n];if(m!==generic[0]||n!==generic[1])continue;
 const nums=Array.from({length:m+n},(_,i)=>Array.from({length:n+m},(_,j)=>i<n?e[j-i]??0:f[j-i+n]??0));const got=det(nums);if(got!==expected&&got!==mod(-expected))throw Error('independent resultant '+[i,j,r,got,expected,m,n]);count++
 }}
 return count;
}

const polynomialOperations = pairPolynomial();
const exceptions = [];
let pairs = 0, divisors = 0;
for (let i=0; i<5; i++) {
  for (let j=0; j<3; j++) {
    const determinant = polynomialOperations.pair(i,j);
    if (!determinant.length) {
      if (i!==0 || j!==0) throw Error('Unexpected generic root');
      continue;
    }
    const check = ratCands(determinant);
    pairs++;
    divisors += check.divisors;
    for (const twiceRatio of check.roots) exceptions.push([i,j,twiceRatio]);
  }
}
if (pairs!==14 || divisors!==648 || JSON.stringify(exceptions)!==JSON.stringify([[1,0,'14']])) throw Error('Singleton eliminant');
const supports = tripleScan();
const exceptionalRows = [['2-AB-01-sq-0','6'],['2-AB-04-sq-0','4'],['2-AB-13-sq-0','4']];
if (supports.total!==144 || supports.linear!==54 || supports.ordinary!==144 || supports.rationalChecks!==1117 ||
    JSON.stringify(supports.rat)!==JSON.stringify(exceptionalRows)) throw Error('Distinct root supports');
const modularChecks = independentPairAudit(polynomialOperations);
if (modularChecks!==669) throw Error('Independent determinant replay');
console.log({pairs, divisors, exceptions, supports, modularChecks});
