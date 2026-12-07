// Physical projective point replay, partial-function cap generator.
const assert=(x,m)=>{if(!x)throw Error(m)};
const mod=x=>(x%3+3)%3;
const P=Array.from({length:27},(_,i)=>[Math.floor(i/9),Math.floor(i/3)%3,i%3]);
const D=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]];
const code=a=>a.reduce((n,x)=>3*n+x,0);
const pc=a=>{let r=0;for(;a;a&=a-1)r++;return r;};
function pts(m){let out=[];for(;m;m&=m-1)out.push(31-Math.clz32(m&-m));return out;}
function cap(A){for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
 if(D.some(d=>[1,2].some(k=>d.every((v,l)=>mod(A[i][l]-A[j][l]-k*v)===0))))return false;
 for(let k=0;k<j;k++)if(A[i].every((v,l)=>mod(v+A[j][l]+A[k][l])===0))return false;
}return true;}
const by=Array.from({length:7},()=>[]);
for(let u=0;u<4**9;u++){
 let n=u,A=[];for(let i=0;i<9;i++){let z=n%4;n=Math.floor(n/4);if(z<3)A.push(P[3*i+z]);}
 if(cap(A))by[A.length].push(A.reduce((m,a)=>m|(1<<code(a)),0));
}
assert(by.map(a=>a.length).join(',')==='1,27,243,864,1080,162,27','cap histogram');
const translate=(m,t)=>pts(m).reduce((s,x)=>s|(1<<code(P[x].map((v,l)=>mod(v+P[t][l])))),0);
const rep=by.map(a=>a.filter(m=>Array.from({length:27},(_,t)=>translate(m,t)).every(x=>m<=x)));
assert(rep.slice(4).map(a=>a.length).join(',')==='40,6,1','translation reps');
// Construct actual physical projective points in F3^5. Coordinates normalized by quotient first.
const Q=[[1,0],[0,1],[1,1],[1,2]];
const H=D.map(d=>d.concat([0,0]));
const lift=(m,q)=>pts(m).map(x=>P[x].concat(Q[q]));
const target=(v,q)=>{let [x,y]=v.slice(3);if(!x&&!y)return -1;
 const k=x||y;if(mod(k*x)!==Q[q][0]||mod(k*y)!==Q[q][1])return -1;
 return code(v.slice(0,3).map(t=>mod(k*t)));};
// Direct pair-line generation: if the other projective point on a secant lands in q, forbid it.
function forbidden(A,q){let m=0;
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(const k of [1,2]){
  const v=A[i].map((x,l)=>mod(x+k*A[j][l]));const p=target(v,q);if(p>=0)m|=1<<p;
 }
 return m;
}
let pairs=0,tests=0,survivors=0,max=0;const profiles={};
for(let sa=4;sa<=6;sa++)for(let sb=4;sb<=sa;sb++)for(const a of rep[sa])for(const b of rep[sb]){
 pairs++;const B=H.concat(lift(a,0),lift(b,1));const fc=forbidden(B,2),fd=forbidden(B,3);
 const low=Math.max(0,16-sa-2*sb);
 const C=[],E=[];
 for(let s=low;s<=sb;s++)for(const m of by[s]){
  if(!(m&fc))C.push([s,m]);if(!(m&fd))E.push([s,m]);
 }
 for(const [sc,c] of C){const f=forbidden(B.concat(lift(c,2)),3);
  for(const [sd,d] of E){let total=sa+sb+sc+sd;if(total<16)continue;tests++;
   if(d&f)continue;survivors++;max=Math.max(max,total);const k=[sa,sb,sc,sd].sort((x,y)=>y-x).join(',');profiles[k]=(profiles[k]||0)+1;
  }
 }
}
const expected={'4,4,4,4':20286,'5,4,4,3':3840,'5,5,4,2':960,'6,4,3,3':320,'6,4,4,2':960,'6,5,4,1':192,'6,6,4,0':32};
assert(pairs===1923&&tests===39709272&&survivors===26590&&max===16,'census');
assert(Object.keys(profiles).length===Object.keys(expected).length&&Object.keys(expected).every(k=>expected[k]===profiles[k]),'profiles');
console.log(JSON.stringify({pairs,tests,survivors,max,profiles},null,2));
