// Exact configuration enumeration for cross pairs in a four-coloured matching.
let D=3;
const trim=a=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe coefficient');a=a.slice();while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(p,q,k=1)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+k*(q[i]||0)));
const mul=(a,b)=>{let c=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){const v=a[i]*b[j];if(!Number.isSafeInteger(v))throw Error("unsafe product");c[i+j]=(c[i+j]||0)+v;if(!Number.isSafeInteger(c[i+j]))throw Error("unsafe partial sum")};return trim(c)};
const scale=(p,n)=>trim(p.map(x=>n*x));
function gcdInt(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
function prim(p){p=trim(p);if(!p.length)return [];let g=p.reduce(gcdInt,0)*Math.sign(p[p.length-1]);return p.map(x=>x/g)}

const absI=x=>x<0n?-x:x;
function gcdI(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a}
function F(x,y=0n,z=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);z=BigInt(z);if(!z)throw Error('zero denominator');let d=gcdI(gcdI(x,y),z)*(z<0n?-1n:1n);return [x/d,y/d,z/d]}
function A(x,y){x=F(x);y=F(y);return F(x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2])}
function N(x){x=F(x);return F(-x[0],-x[1],x[2])}
function S(x,y){return A(x,N(y))}
function M(x,y){x=F(x);y=F(y);return F(x[0]*y[0]+BigInt(D)*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2])}
function sg(x){x=F(x);const [a,b]=x;const s=z=>z===0n?0:z>0n?1:-1;if(!a)return s(b);if(!b||s(a)===s(b))return s(a);return s(a)*s(a*a-BigInt(D)*b*b)}

const determinantCounts={};
const permitted=new Map([
 [String([0,-3,1]),[[0,1],[-3,1]]], [String([1,-4,1]),[[1,-4,1]]],
 [String([-1,3]),[[-1,3]]], [String([0,0,-3,1]),[[0,1],[0,1],[-3,1]]],
 [String([0,0,-2,1]),[[0,1],[0,1],[-2,1]]], [String([1,-2,-2,1]),[[1,1],[1,-3,1]]],
 [String([0,1,-4,1]),[[0,1],[1,-4,1]]], [String([-1,2]),[[-1,2]]],
 [String([0,-1,3]),[[0,1],[-1,3]]]
]);
for(let mask=0;mask<64;mask++){
  const [a,b,c,d,e,f]=Array.from({length:6},(_,i)=>mask>>i&1?[0,1]:[1]);
  const u=add(add(a,b),d,-1),v=add(add(a,c),e,-1),w=add(add(b,c),f,-1);
  let raw=add(add(add(add(scale(mul(a,mul(b,c)),8),scale(mul(u,mul(v,w)),2)),
    scale(mul(a,mul(w,w)),-2)),scale(mul(b,mul(v,v)),-2)),scale(mul(c,mul(u,u)),-2));
  const norm=prim(raw),key=String(norm);determinantCounts[key]=(determinantCounts[key]||0)+1;
  if(mask===0||mask===63){if(key!==(mask===0?'1':'0,0,0,1'))throw Error('constant pattern');continue;}
  const factors=permitted.get(key);
  if(!factors || String(prim(factors.reduce(mul,[1])))!==key)throw Error('unrecognized Gram polynomial');
}

const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const trials=[[1,F(2)],[1,F(3)],[3,F(2,1)],[5,F(3,1,2)]];
const report=[],decks=new Map();
const addP=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])],subP=(a,b)=>[S(a[0],b[0]),S(a[1],b[1])],sm=(a,x)=>[M(a,x[0]),M(a,x[1])];
for(const [delta,rat] of trials){
  D=delta;
  let accepted=0,mutual4=0,max=0,partial=[0,0,0,0,0],candCounts={};
  const one=F(1),zero=F(0);
  function div(a,b){a=F(a);b=F(b);return M(a,F(b[2]*b[0],-b[2]*b[1],b[0]*b[0]-BigInt(D)*b[1]*b[1]));}
  const eq=(a,b)=>sg(S(a,b))===0;
  for(let mask=1;mask<63;mask++){
    let m=Array.from({length:4},()=>Array(4).fill(zero));
    edges.forEach(([i,j],k)=>m[i][j]=m[j][i]=(mask>>k&1)?rat:one);
    const a=m[0][1],b=m[0][2],g=S(A(a,b),m[1][2]);
    const dist=(u,v)=>{const [x,y]=subP(u,v);return A(A(M(a,M(x,x)),M(g,M(x,y))),M(b,M(y,y)));};
    function attach(p,q,r,R,Sq,Gt,da,db,dc){
      const g=S(A(R,Sq),Gt),den=S(M(4,M(R,Sq)),M(g,g));
      if(sg(den)<=0)throw Error('degenerate frame');
      const u=S(A(R,da),db),v=S(A(Sq,da),dc);
      const al=div(S(M(2,M(Sq,u)),M(g,v)),den),be=div(S(M(2,M(R,v)),M(g,u)),den);
      return addP(p,addP(sm(al,subP(q,p)),sm(be,subP(r,p))));
    }
    let V=[[zero,zero],[one,zero],[zero,one]];
    let fourth=attach(...V,a,b,m[1][2],m[0][3],m[1][3],m[2][3]);
    if(!V.every((x,i)=>eq(dist(x,fourth),m[i][3])))continue;
    V.push(fourth);accepted++;
    const pool=[];
    for(let k=0;k<4;k++){
      const [i,j,l]=[0,1,2,3].filter(a=>a!==k);let choices=[];
      for(let c=0;c<8;c++){
        const z=Array.from({length:3},(_,t)=>c>>t&1?rat:one);
        const site=attach(V[i],V[j],V[l],m[i][j],m[i][l],m[j][l],...z);
        if(![i,j,l].every((h,s)=>eq(dist(site,V[h]),z[s]))||V.some(x=>eq(dist(site,x),zero)))continue;
        choices.push(site);
      }pool.push(choices);
    }
    const ck=pool.map(p=>p.length).sort((x,y)=>x-y).join(',');
    candCounts[ck]=(candCounts[ck]??0)+1;
    function cover(k,chosen){
      if(k===4){max=Math.max(max,chosen.length);partial[chosen.length]++;if(chosen.length===4){
        mutual4++;
        const internal=chosen.map((v,i)=>dist(v,V[i])).sort((a,b)=>sg(S(a,b)));
        const key=internal.map(z=>z.join(',')).join('/');
        decks.set(key,(decks.get(key)||0)+1);
        if(D!==3 || !eq(internal[0],2) || !eq(internal[1],2) ||
            !eq(internal[2],F(4,2)) || !eq(internal[3],F(4,2)))throw Error('unexpected matching');
      }return;}
      cover(k+1,chosen);
      for(const z of pool[k])if(chosen.every(x=>eq(dist(z,x),one)||eq(dist(z,x),rat)))cover(k+1,[...chosen,z]);
    }cover(0,[]);
  }
  report.push({field:delta,ratio:rat.map(String),accepted,mutual4,max,partial,candCounts});
}
const receipt={determinantCounts,field_trials:report,internal_profiles:Object.fromEntries(decks)};
if(report.reduce((a,x)=>a+x.mutual4,0)!==48 || report.reduce((a,x)=>a+x.accepted,0)!==49)throw Error("unexpected coverage");
console.log(JSON.stringify(receipt,null,2));
