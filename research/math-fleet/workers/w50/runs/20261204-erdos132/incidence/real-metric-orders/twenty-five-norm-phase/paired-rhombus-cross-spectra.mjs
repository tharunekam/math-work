// Exact squared-distance equalities for two equilateral rhombi whose long diagonals attain the global diameter.
// Coordinates use the real form 3*x*x+y*y. Every row has six variables followed by its constant term.
const mod=n=>(n%5+5)%5;
const points=[[1,0],[-1,0],[0,1],[0,-1]];
const edges=[];for(const [x,y] of points)for(const [u,v] of points){edges.push([-2*x,-2*y,2*u,2*v,-2*(3*x*u+y*v),6*(x*v-y*u),3*x*x+y*y+3*u*u+v*v]);}
const classes=new Map();
for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(mod(a*a+3*b*b)===1)for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(x||y){
 const u=mod(a*x+3*b*y),v=mod(-b*x+a*y),co=[x,y,u,v],base=edges.map(r=>mod(co.reduce((s,z,i)=>s+z*r[i],0)));
 const named=[];const code=base.map(z=>{if(!named.includes(z))named.push(z);return named.indexOf(z)}),key=code.join(",");
 if(!classes.has(key))classes.set(key,{code,modes:[]});classes.get(key).modes.push({a,b,x,y,u,v});
}
function partitions(code,limit,cb){
 const blocks=[],owner=[],tag=new Array(16);
 function more(i){if(i===16){cb(tag);return;}for(let j=0;j<blocks.length;j++)if(owner[j]===code[i]){tag[i]=blocks[j];more(i+1);}
  if(blocks.length<limit){tag[i]=i;blocks.push(i);owner.push(code[i]);more(i+1);blocks.pop();owner.pop();}
 }more(0);
}
function orbit(code){
 const ks=[0,1,2,3],keys=[];
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let tr=0;tr<2;tr++){
  const flip=(i,k)=>i^((k>>(i>>1))&1),k=[];for(const i of ks)for(const j of ks){
   const ii=flip(i,a),jj=flip(j,b);k.push(code[tr?4*jj+ii:4*ii+jj]);}
  const seen=[];keys.push(k.map(v=>{if(!seen.includes(v))seen.push(v);return seen.indexOf(v)}).join(","));
 }return keys.sort()[0];
}
const reduced=new Map();for(const g of classes.values()){const key=orbit(g.code);if(!reduced.has(key))reduced.set(key,g);}
const modp=x=>(x%101+101)%101, invp=Array.from({length:101},(_,x)=>{for(let z=1;z<101;z++)if(x*z%101===1)return z;return 0;});
const abs=x=>x<0n?-x:x, gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;};
function normalize(row){const d=row.reduce((g,x)=>gcd(g,abs(x)),0n);if(!d)return row;const s=row.find(z=>z!==0n)<0n?-d:d;return row.map(z=>z/s);}
function exact(base){const r=base.map(z=>z.map(BigInt));let hh=0;
 for(let i=0;i<7&&hh<r.length;i++){let j=hh;while(j<r.length&&!r[j][i])j++;if(j===r.length)continue;
  [r[hh],r[j]]=[normalize(r[j]),r[hh]];const v=r[hh];
  for(let w=0;w<r.length;w++)if(w!==hh&&r[w][i]){const a=v[i],b=r[w][i];r[w]=normalize(r[w].map((x,k)=>x*a-v[k]*b));}hh++;
 }return r.slice(0,hh).map(z=>normalize(z).map(String));}
function inspect(code,limit){let count=0,full=0,possible=0;const spaces=new Map();
 partitions(code,limit,tag=>{count++;const modRows=new Array(7),base=[];
  for(let j=0;j<16;j++)if(j!==tag[j]){
   const row=edges[j].map((v,i)=>v-edges[tag[j]][i]),m=row.map(modp);
   for(let k=0;k<7;k++)if(m[k]){if(modRows[k]){const t=m[k],u=modRows[k];for(let h=k;h<7;h++)m[h]=modp(m[h]-t*u[h]);}else{const q=invp[m[k]];for(let h=k;h<7;h++)m[h]=m[h]*q%101;modRows[k]=m;base.push(row);break;}}
  }
  if(base.length===7){full++;return;}
  // For a verified characteristic-zero row space keep ALL imposed equalities.
  const all=[];for(let j=0;j<16;j++)if(j!==tag[j])all.push(edges[j].map((v,i)=>v-edges[tag[j]][i]));
  const E=exact(all);if(E.some(row=>row.slice(0,6).every(x=>x==="0")&&row[6]!=="0")){full++;return;}
  possible++;const key=JSON.stringify(E);let x=spaces.get(key);if(!x){x={E,example:[...tag],count:0};spaces.set(key,x);}x.count++;
 });
 return {count,full,possible,spaces:[...spaces.values()]};}
function fraction(p,q=1n){p=BigInt(p);q=BigInt(q);const d=gcd(abs(p),abs(q))*(q<0n?-1n:1n);return [p/d,q/d];}
const plus=(p,q)=>fraction(p[0]*q[1]+q[0]*p[1],p[1]*q[1]);
const times=(p,q)=>fraction(p[0]*q[0],p[1]*q[1]);
const less=(p,q)=>p[0]*q[1]<q[0]*p[1];
function fixed(rows,i){const z=rows.find(row=>row[i]!==0n && row.slice(0,6).every((v,k)=>k===i||v===0n));return z?fraction(-z[6],z[i]):null;}
function discharge(space){
 const E=space.E.map(r=>r.map(BigInt)),A=fixed(E,4),B=fixed(E,5);
 if(B&&B[0]===0n)return "parallel diameters";
 if(!A||!B)throw Error("unexpected free orientation");
 const [a,d]=A,[b,e]=B;
 if(a*a*e*e+3n*b*b*d*d!==e*e*d*d)return "rotation norm";
 const v=[[-a*e,-3n*b*d,d*e,0n,0n,0n,0n],[b*d,-a*e,0n,d*e,0n,0n,0n]];
 const T=exact([...E,...v]).map(r=>r.map(BigInt));
 if(T.some(row=>row.slice(0,6).every(x=>x===0n)&&row[6]!==0n))return "axis coordinates inconsistent";
 const X=fixed(T,0),Y=fixed(T,1),integral=v=>v&&v[1]%5n!==0n;
 if(integral(X)&&integral(Y))return "integral center";
 if(X&&Y){
  for(const p of [-1n,1n])for(const q of [-1n,1n]){
   const x=plus(plus(times(X,fraction(1n,3n)),fraction(p)),times(A,fraction(q)));
   const y=plus(Y,times(B,fraction(3n*q)));
   const D=plus(times(fraction(3n),times(x,x)),times(y,y));
   if(!less(D,fraction(12n)))return "forbidden cross diameter";
  }
 }
 if(!X&&integral(Y))return "parallel residue displacement";
 throw Error("unresolved center location");
}
const results=[];
for(const cap of [6,7]){
 const cases=[];
 for(const g of reduced.values()){
  const s=inspect(g.code,cap),reasons={};
  const details=s.spaces.map(space=>{const reason=discharge(space);reasons[reason]=(reasons[reason]||0)+1;
   if(cap===6&&reason==="parallel residue displacement")throw Error("unexpected six-hue family");
   return {...space,reason};});
  cases.push({leadingCode:g.code,representativeMode:g.modes[0],partitions:s.count,inconsistent:s.full,
   consistent:s.possible,spaces:s.spaces.length,reasons,details});
 }
 results.push({cap,cases});
}
console.log(JSON.stringify({leadingCodes:classes.size,relabelingOrbits:reduced.size,results},null,2));
