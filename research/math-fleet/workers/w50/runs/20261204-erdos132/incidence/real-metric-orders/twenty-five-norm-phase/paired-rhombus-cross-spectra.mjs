import {pathToFileURL} from "node:url";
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
  if(((a%2)^(a>>1)^(b%2)^(b>>1))!==0)continue;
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
// For each affine row space impose R=((a,-b),(3b,a)), a²+3b²=1,
// then set t=b/(1+a). Eliminate X,Y by all 3-column minors over Q[t].
const trim=p=>{while(p.length&&p.at(-1)===0n)p.pop();return p;};
const sub=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)-(q[i]||0n)));
function product(p,q){
 if(!p.length||!q.length)return [];
 const ans=Array(p.length+q.length-1).fill(0n);
 for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)ans[i+j]+=p[i]*q[j];
 return trim(ans);
}
const scaled=(p,k)=>trim(p.map(a=>a*k));
const primitive=p=>{const g=p.reduce((d,x)=>gcd(d,abs(x)),0n);
 if(!g)return [];const d=p.at(-1)<0n?-g:g;return p.map(v=>v/d);};
function polynomialGcd(p,q){
 while(q.length){let rem=p;
  while(rem.length>=q.length){const shift=Array(rem.length-q.length).fill(0n);
   rem=primitive(sub(scaled(rem,q.at(-1)),shift.concat(scaled(q,rem.at(-1)))));
  }
  p=q;q=rem;
 }
 return primitive(p);
}
function removeLinear(p,n,d){
 for(;;){
  if(p.length<2)return p;
  const q=Array(p.length-1).fill(0n);let carry=0n;
  for(let i=p.length-1;i>=1;i--){const w=p[i]+n*carry;if(w%d!==0n)return p;q[i-1]=w/d;carry=q[i-1];}
  if(p[0]+n*carry!==0n)return p;
  p=primitive(q);
 }
}
function projected(rows){
 return rows.map(row=>{const [x,y,U,V,a,b,c]=row.map(BigInt);
   return [[x+U,-2n*V,3n*(x-U)],[y+V,6n*U,3n*(y-V)],[a+c,2n*b,3n*(c-a)]].map(trim);});
}
const det2=(a,b,c,d)=>sub(product(a,d),product(b,c));
function minors(rows){
 let divisor=[];
 for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const [a,b,c]=rows[i],[d,e,f]=rows[j],[h,l,m]=rows[k];
  const v=sub(sub(product(a,det2(e,f,l,m)),product(b,det2(d,f,h,m))),scaled(product(c,det2(d,e,h,l)),-1n));
  divisor=polynomialGcd(divisor,v);
  if(divisor.length===1)return divisor;
 }
 if(!divisor.length)throw Error("unconstrained rotation");
 return divisor;
}
function checkAngle(space,mode){
 const residue=mode.a===1&&mode.b===0?0:mode.a===2&&mode.b===2?4:null;
 if(residue===null)throw Error("unhandled residual orientation");
 const g=minors(projected(space.E));
 let rest=removeLinear(g,residue===0?0n:-1n,1n),special=false;
 if(residue===4){
  const h=removeLinear(rest,1n,9n);
  if(h.length<rest.length){
   special=true;
   const extension=[[-13,-9,14,0,0,0,0],[3,-13,0,14,0,0,0],[0,0,0,0,14,0,-13],[0,0,0,0,0,14,-3]];
   const E=exact([...space.E,...extension]);
   if(!E.some(row=>row.slice(0,6).every(x=>x==="0")&&row[6]!=="0"))throw Error("possible 1/9 exception");
  }
  rest=h;
 }
 const residueValue=rest.reduceRight((r,x)=>x+BigInt(residue)*r,0n);
 if(residueValue%5n===0n)throw Error("unresolved rotation");
 return {allowsFrame:g.length>rest.length,exceptionChecked:special};
}
export {exact,projected,minors,removeLinear};
const direct=process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href;
if(direct){
const cases=[];
for(const sample of reduced.values()) {
 const cap5=inspect(sample.code,5),cap8=inspect(sample.code,8);
 for(const s of cap5.spaces){
  const E=s.E.map(row=>row.map(BigInt)),a=E.find(r=>r[4]&&r.slice(0,6).every((x,j)=>j===4||x===0n)),
    b=E.find(r=>r[5]&&r.slice(0,6).every((x,j)=>j===5||x===0n));
  if(!a||!b||a[6]**2n*b[5]**2n+3n*b[6]**2n*a[4]**2n===a[4]**2n*b[5]**2n)throw Error("possible five hues");
 }
 const results=cap8.spaces.map(s=>checkAngle(s,sample.modes[0]));
 if(sample.modes.some(m=>m.a!==sample.modes[0].a||m.b!==sample.modes[0].b))throw Error("orientation ambiguity");
 cases.push({residue:sample.modes[0],code:sample.code,
  five:{partitions:cap5.count,consistent:cap5.possible,spaces:cap5.spaces.length},
  eight:{partitions:cap8.count,consistent:cap8.possible,spaces:cap8.spaces.length,specials:results.filter(r=>r.exceptionChecked).length}});
}
console.log(JSON.stringify({leadingCodes:classes.size,orientedCharts:reduced.size,cases},null,2));

}
