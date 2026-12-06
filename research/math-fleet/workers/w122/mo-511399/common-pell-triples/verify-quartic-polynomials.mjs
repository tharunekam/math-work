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
 return {add,sub,scale,mul,exact,res,ed,es,em};
}

function polynomialIntOps(){
 const {add,mul,sub,scale,exact}=pairPolynomial();function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function primitive(a){if(!a.length)return a;let c=a.reduce(gcd,0n);if(a.at(-1)<0n)c=-c;return a.map(x=>x/c)}
 function pgcd(a,b){a=primitive(a);b=primitive(b);while(b.length){while(a.length>=b.length){const d=a.length-b.length;a=primitive(sub(scale(a,b.at(-1)),Array(d).fill(0n).concat(scale(b,a.at(-1)))))}[a,b]=[b,a]}return a}
 function sf(p){p=primitive(p);let g=pgcd(p,p.slice(1).map((x,i)=>x*BigInt(i+1))),w=exact(p.slice(),g),z=[1n],j=1;while(w.length>1){let y=pgcd(w,g),a=exact(w.slice(),y);if(j%2)z=mul(z,a);w=y;g=exact(g.slice(),y);j++}if(g.length>1)throw Error('Inseparable prime zero');return primitive(z)}
 function divisors(v){v=v<0n?-v:v;let zs=[1n];for(let k=2n;k*k<=v;k+=k===2n?1n:2n){if(v%k)continue;let z=1n,a=[];while(v%k===0n){v/=k;z*=k;a.push(...zs.map(x=>x*z))}zs.push(...a)}return v>1n?[...zs,...zs.map(x=>x*v)]:zs}
 function rootsR(p){p=primitive(p);if(!p.length)throw Error('zero eliminant');while(p.length>1&&!p[0])p.shift();const rs=[];for(let num of divisors(p[0]))for(let den of divisors(p.at(-1))){if(gcd(num,den)>1n)continue;let v=0n,d=1n;for(let i=p.length-1;i>=0;i--){v=v*num+p[i]*d;d*=den}if(!v)rs.push([num,den])}return rs}
 return {primitive,pgcd,sf,rootsR,gcd}
}

function liftLine(s,origin=2){const {es,ed,em,scale,add,res,scalar}=pairPolynomial();let [num,den]=s.map(BigInt);const x=[[num,-BigInt(origin)*den],[0n,den]],d=[[den]],b=[[],[1n]],c=[[1n],[-3n],[5n],[-4n],[1n]];const u=ed(d,x),v=ed(d,em(b,x)),w=ed(d,em(c,x)),der=w.slice(1).map((p,i)=>scale(p,i+1));return [res(w,der),res(w,u),res(w,v)]}

function lineCases(){const {add,mul,scale}=pairPolynomial(),{sf,rootsR}=polynomialIntOps();let work=[];for(const s of [[-1,1],[-1,2],[1,1]]){const factors=liftLine(s),cands=new Map();for(const f of factors)for(const pair of rootsR(f)){cands.set(pair.join('/'),pair)}let rows=[];for(const [tag,[num,den]] of cands){const [a,b]=s.map(BigInt);const h=[a*den,0n,b*num],d=b*den,t2=[2n,0n,1n],C=[-1n,0n,1n,0n,5n,0n,4n,0n,1n],parts=[[1n],t2,C].map(p=>add([d],mul(p,h)));const full=parts.reduce(mul);rows.push([tag,sf(full).map(String)])}work.push([s,rows])}return work}

function squareQuarticObstruction(){const {add,sub,mul,scale,em,ed,exact}=pairPolynomial(),{pgcd,primitive,rootsR}=polynomialIntOps();const h=[[0n,8n,9n],[0n,0n,4n,6n],[0n,0n,0n,0n,1n]],cr=[1n,-3n,5n,-4n,1n].map(x=>[x]);const w=ed([[4n,4n]],em(cr,h)),b=[0n,0n,1n];const top=[,,,b]; // Clear the Laurent denominators before solving for the top coefficients. 
 const E=[0n,1n];let den=[16n];for(let j=0;j<8;j++)den=mul(den,E);const den2=mul(den,den);top[3]=mul(b,den);for(let j=2;j>=0;j--){let p=mul(den2,w[j+3]);for(let i=j+1;i<=2;i++)p=sub(p,mul(top[i],top[j+3-i]));top[j]=exact(p,scale(top[3],2))}
 const sq=em(top,top),bad=[];for(let i=0;i<3;i++){let p=sub(sq[i],mul(w[i],den2));bad.push(primitive(p))}let g=bad.reduce(pgcd);while(g.length>1&&!g[0])g.shift();return [g.map(String),rootsR(g).map(z=>z.map(String)),rootsR(g.map((v,i)=>i%2?-v:v)).map(z=>z.map(String)),bad.map(p=>p.length-1),top.map(p=>p.map(String))]}
const quadratic = squareQuarticObstruction();
if (quadratic[0].join()!=='1') throw Error('Residual equations have a common root');
const expected = [
  [[-1,1],[['1/1',['-2','0','0','0','2','0','1']]]],
  [[-1,2],[['1/4',['3','0','-3','0','-3','0','0','0','1']]]],
  [[1,1],[['1/1',['1']]]]
];
if (JSON.stringify(lineCases())!==JSON.stringify(expected)) throw Error('Linear specializations');
const {rootsR,sf}=polynomialIntOps();
for(const a of [0,1]){
  const roots=rootsR(liftLine([-1,1],a)[0]).map(x=>x.join('/'));
  if(roots.join()!==(a===0?'1/1':''))throw Error('Generic linear root');
}
const {mul,add,exact}=pairPolynomial();
const remaining=exact(add([3n],mul([1n,-3n,5n,-4n,1n],[-2n,2n,1n])),[1n,-1n,1n]);
if(sf(remaining).length!==5)throw Error('Residual quartic');
console.log({quadraticGcd:quadratic[0],linearCases:lineCases(),residualQuartic:remaining.map(String)});
