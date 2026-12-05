// Rational points of the full Sadowski parameter conic, including nonintegral t.
const fs=require('fs');
const raw=fs.readFileSync(__dirname+'/../published-dn.cjs','utf8').split("const fs = require('fs');")[0];
const M=new Function(raw+'return {Q,q,j,add,neg,sub,mul,div,cmp,sq,exact,V,gcd,gcdQ,cliqueNormalization};')();
const {Q,q,j,add,neg,sub,mul,div,cmp,sq,exact,V,gcd,gcdQ,cliqueNormalization}=M;
const one=Q(1),zero=Q(0),val=(T,cs)=>cs.reduce((a,b)=>add(mul(a,T),Q(b)),zero);
let bound=Number(process.argv[2]),need=Number(process.argv[3]||6),drop=process.argv[4],stats={height:bound,need,drop,slopes:0,distinctFibers:0,realPossible:0,commonGcdPossible:0,hits:[],examples:[]},seen=new Set();
if(![4,5,6].includes(need)||need===4&&!['t','neighbor'].includes(drop))throw Error('expected four, five or six marks');
function check(M,N){
 if(!N||M*M===33n*N*N)return;
 const v=q(M,N),d=M*M-33n*N*N,t=q(4n*M*M-54n*M*N+178n*N*N,d),s=q(-27n*M*M+310n*M*N-891n*N*N,d);
 if(cmp(sq(s),val(t,[33,46,17])))throw Error('wrong parameter');
 stats.slopes++;if(seen.has(j(t)))return;seen.add(j(t));
 const A=[one,val(t,[12,7]),val(t,[12,19,8])];
 if(A.some(z=>!z[0])||new Set(A.map(j)).size!==3)return;
 const mid=val(t,[21,13]),sd=mul(Q(3),s);
 const T=[zero,t,div(add(mid,sd),Q(2)),div(sub(mid,sd),Q(2)),val(t,[4,1]),mul(val(t,[16,20,5]),val(t,[144,276,157,24]))];
 if(new Set(T.map(j)).size!==6)return;
 if(need<=5)T.shift();
 if(need===4)T.splice(drop==='t'?0:3,1);
 const rs=A.map(a=>div(Q(-1),a));
 if(T.some(x=>rs.some(r=>!cmp(r,x))))return;
 stats.distinctFibers++;
 let possible=false,passed=false;
 for(let pole=-1;pole<3;pole++){
  const map=x=>pole===-1?x:div(one,sub(x,rs[pole]));
  const B=(pole===-1?rs:[zero,...rs.filter((_,i)=>i!==pole).map(map)]).slice().sort(cmp),S=T.map(map),W=sub(B[2],B[0]);
  for(let si of [-1,1]){
   let F=si===1?B[0]:B[2],V=S.map(z=>mul(Q(si),sub(z,F)));
   if(V.some(v=>cmp(v,mul(Q(2),W))<=0))continue;
   possible=true;
   if(cmp(V.reduce(gcdQ,zero),W)<=0)continue;
   passed=true;
  }
 }
 if(possible){stats.realPossible++;if(stats.examples.length<8)stats.examples.push({t,M,N})}
 if(passed){stats.commonGcdPossible++;let r=cliqueNormalization(rs,T,need);stats.hits.push(...r.ys.map(w=>({t,w})))}
}
for(let n=1;n<=bound;n++)for(let m=-bound;m<=bound;m++)if(gcd(BigInt(m),BigInt(n))===1n)check(BigInt(m),BigInt(n));
// v=infinity gives t=4, already included by the tangent v=155/27 for bounds >=155.
// check it explicitly through that second finite representative for smaller boxes.
check(155n,27n);console.log(j(stats));
