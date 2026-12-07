const {ternaryUpper}=require("./ternary-third.cjs");
function rationalPlace(f){
 const abs=x=>x<0n?-x:x,gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x};
 const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error('division by zero');let g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]};
 const p=x=>typeof x==='string'?q(...x.split('/')):q(x);
 const add=(x,y)=>q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]);
 const F=f?f.map(p):[q(0),q(1)],n=F.length-1,red=F.slice(0,-1).map(c=>neg(div(c,F[n]))),zero=()=>Array.from({length:n},()=>q(0)),powbasis=i=>{const z=zero();z[i]=q(1);return z},read=v=>typeof v==='string'?[p(v)]:v.map(p);
 const prod=(a,b)=>{const z=Array.from({length:2*n-1},()=>q(0));for(let i=0;i<n;i++)for(let j=0;j<n;j++)z[i+j]=add(z[i+j],mul(a[i],b[j]));for(let i=2*n-2;i>=n;i--)for(let j=0;j<n;j++)z[i-n+j]=add(z[i-n+j],mul(z[i],red[j]));return z.slice(0,n)};
 const matrix=a=>{const cs=Array.from({length:n},(_,i)=>prod(a,powbasis(i)));return cs.map((_,i)=>cs.map(col=>col[i]))};
 function quotient(a,b){const m=matrix(b).map((row,i)=>[...row,a[i]]);for(let i=0;i<n;i++){let j=i;while(j<n&&!m[j][i][0])j++;if(j===n)throw Error('singular');[m[i],m[j]]=[m[j],m[i]];const v=m[i][i];m[i]=m[i].map(x=>div(x,v));for(j=0;j<n;j++)if(j!==i){const w=m[j][i];m[j]=m[j].map((x,k)=>sub(x,mul(w,m[i][k])))}}return m.map(row=>row[n])}
 function charpoly(a){const tr=[],co=[q(1)];let w=powbasis(0);for(let i=1;i<=n;i++){w=prod(w,a);const M=matrix(w);tr[i]=M.reduce((s,row,j)=>add(s,row[j]),q(0));let v=q(0);for(let j=1;j<=i;j++)v=add(v,mul(tr[j],co[i-j]));co.push(neg(div(v,q(i))))}return co}
 function normed(z,s,scale){return quotient(read(z),read(s)).map(e=>mul(e,q(scale)))}
 function equalsInteger(z,m){return z.every((e,i)=>e[0]===(i===0?BigInt(m):0n)*e[1])}
 return {read,zero,prod,quotient,addV:(a,b)=>a.map((x,i)=>add(x,b[i])),subV:(a,b)=>a.map((x,i)=>sub(x,b[i])),scale:(a,b,c=1)=>a.map(x=>mul(x,q(b,c))),key:a=>a.map(x=>x.join('/')).join(':'),normed,equalsInteger,integralAt:(z,l)=>charpoly(z).every(c=>c[1]%BigInt(l)!==0n),polynomial:z=>charpoly(z).map(q=>q[0].toString()+'/'+q[1].toString())}
}
function filterPoles(rows,solutions,p){
 const out=[],flex=[];
 for(const x of rows){
   const r=solutions[x.id];if(r.flexible){flex.push(x);continue}
   for(const [s,z] of r.solutions.entries()){
     const f=rationalPlace(z.f),base=x.short>=0?x.short:x.D,scale=x.short>=0?1:3;
     if(x.short>=0&&x.D>=0&&!f.equalsInteger(f.normed(z.lengths[x.D],z.lengths[x.short],1),3))continue;
     const tests=z.lengths.map(l=>f.normed(l,z.lengths[base],scale));if(tests.some((t,i)=>i!==x.short&&i!==x.D&&f.integralAt(t,p)))continue;
     out.push({...x,solution:s,f:z.f,lengths:z.lengths,externalPolynomials:tests.map(t=>f.polynomial(t))})
   }
 }return {out,flex}
}
function nineSubsets(k,inputs){
 const add=(i,j)=>(i%3+j%3)%3+3*((Math.floor(i/3)+Math.floor(j/3))%3),neg=x=>(3-x%3)%3+3*((3-Math.floor(x/3))%3);
 const side=(x,y)=>{const t=add(x,neg(y));return t%3===0||Math.floor(t/3)===0?1:2};
 const out=[];
 for(const {n,id,word,ordered,ratio} of inputs){
  const w=[...word].map(Number),h=Math.max(...w)+1,edges=[];let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,w[pos++]]);
  if(h>k+2)continue;for(let short=-1;short<h;short++)for(let D=-1;D<h;D++){
   if(short===D&&short>=0||ordered&&D>=0&&short>=D||h-Number(D>=0)-Number(short>=0)>k)continue; const inner=c=>c===short||c===D; const diam=edges.filter(e=>e[2]===D); if(new Set(diam.flatMap(e=>e.slice(0,2))).size!==2*diam.length)continue;
   if(ordered&&D>=0&&D!==h-1)continue;
   const cell=Array.from({length:n},(_,i)=>i),internal=edges.filter(([, ,z])=>inner(z));
   for(const [i,j] of internal){const u=cell[i],v=cell[j];for(let b=0;b<n;b++)if(cell[b]===v)cell[b]=u}
   if(edges.some(([i,j,z])=>(cell[i]===cell[j])!==inner(z)))continue;
   const names=[...new Set(cell)],sizes=names.map(i=>cell.filter(x=>x===i).length),C=names.length;
   if(C>9||Math.max(...sizes)>4||sizes.some((s,i)=>s===4&&diam.filter(e=>cell[e[0]]===names[i]).length!==1))continue;
   if(internal.length===0||D<0&&short<0)continue;
   const classes=cell.map(x=>names.indexOf(x)),ff=Array.from({length:C},()=>Array.from({length:C},()=>new Set()));
   for(const [i,j,c] of edges)if(!inner(c)){ff[classes[i]][classes[j]].add(c);ff[classes[j]][classes[i]].add(c)}
   let solution=null;
   function assign(vals,used,labels){
     const b=vals.length;if(b===C){solution={vals,labels};return}
     for(const digit of b===0?[0]:b===1?[1]:[0,1,2,3,4,5,6,7,8]){
       if((used>>digit)&1)continue;const next=labels.slice();let good=true;
       for(let j=0;j<b&&good;j++){const r=side(digit,vals[j]);for(const hue of ff[b][j]){
         if(next[hue]&&next[hue]!==r){good=false;break}next[hue]=r;
       }}
       if(good){assign([...vals,digit],used|1<<digit,next);if(solution)return}
     }
   }
   assign([],0,Array(h).fill(0));
   if(solution)out.push({n,id,short,D,sizes,witness:solution,ratio});
  }
 }return out
}
function extendCore(row,word){
 const field=rationalPlace(row.f),{read,zero,prod,quotient,addV:add,subV:sub,scale,key}=field;
 const n=row.n, old=row.lengths.map(read);const newValue=row.short>=0?scale(old[row.short],3):scale(old[row.D],1,3);
 const pal=[...old,newValue],palKeys=new Set(pal.map(key)),z=zero(),iszero=a=>key(a)===key(z);
 let w=Array.from({length:n},()=>Array(n).fill(z)),t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=old[word[t++]];
 let b,c,B,C,M,det;outer:for(b=1;b<n;b++)for(c=b+1;c<n;c++){
   B=w[0][b];C=w[0][c];M=sub(add(B,C),w[b][c]);det=sub(scale(prod(B,C),4),prod(M,M));if(!iszero(det))break outer;
 }
 if(iszero(det))throw Error('collinear');
 const oldSites=w[0].map((d,i)=>({d,l:sub(add(B,d),w[b][i]),m:sub(add(C,d),w[c][i])}));
 const candidates=[];
 for(const d of pal)for(const e of pal)for(const f of pal){
   const l=sub(add(B,d),e),m=sub(add(C,d),f);
   const x=quotient(sub(scale(prod(C,l),2),prod(M,m)),det);
   const y=quotient(sub(scale(prod(B,m),2),prod(M,l)),det);
   if(!iszero(sub(scale(d,2),add(prod(x,l),prod(y,m)))))continue;
   const site={d,l,m,x,y};
   const distance=v=>sub(add(d,v.d),add(prod(x,v.l),prod(y,v.m)));
   if(oldSites.every(v=>palKeys.has(key(distance(v)))))candidates.push(site);
 }
 const count=candidates.length,edges=Array.from({length:count},()=>[]);
 for(let i=0;i<count;i++)for(let j=i+1;j<count;j++){
  const u=candidates[i],v=candidates[j],d=sub(add(u.d,v.d),add(prod(u.x,v.l),prod(u.y,v.m)));
  if(palKeys.has(key(d)))edges[i].push(j);
 }
 let max=0;function clique(s,k){max=Math.max(max,k);for(let j=0;j<s.length;j++){if(k+s.length-j<=max)return;const i=s[j];clique(s.slice(j+1).filter(v=>edges[i].includes(v)),k+1)}}
 clique(Array.from({length:count},(_,i)=>i),0);
 const chosen=[];
 for(let mask=0;mask<2**count;mask++){
  const ids=Array.from({length:count},(_,i)=>i).filter(i=>mask>>i&1);
  if(ids.length<3 || ids.some((i,t)=>ids.slice(t+1).some(j=>!edges[i].includes(j))))continue;
  const ps=[...oldSites,...ids.map(i=>candidates[i])],N=ps.length;
  const keys=pal.map(key),word=[];
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
    let d=i<n&&j<n?w[i][j]:sub(add(ps[i].d,ps[j].d),add(prod(ps[j].x,ps[i].l),prod(ps[j].y,ps[i].m)));
    let t=keys.indexOf(key(d));if(t<0)throw Error('missing');word.push(t);
  }
  let s=row.short<0?pal.length-1:row.short,D=row.D<0?pal.length-1:row.D;
  const inner=word.filter(v=>v===s||v===D).length;
  const assignments=ternaryUpper(5,[{n:N,id:row.id,word,ordered:false}]).filter(r=>r.short===s&&r.D===D);
  chosen.push({n:N,internal:inner,survives:assignments.length});
 }
 return {chosen,id:row.id,short:row.short,D:row.D,cells:row.sizes.length,solution:row.solution,candidates:count,maxExtra:max};
}
function checkThirdFive(L9,solutions,high,ternaryUpper){
 const inputs=L9.patterns.map((word,id)=>({n:9,id,word,ordered:false}));
 const cores=nineSubsets(5,inputs).filter(r=>r.sizes.length>=4 && (r.short<0 || r.D<0));
 const sieve=filterPoles(cores,solutions.by_pattern,3);
 if(sieve.flex.length || sieve.out.some(r=>r.lengths.length!==6))throw Error('incomplete nine-core palette');
 const extensions=sieve.out.map(r=>extendCore(r,L9.patterns[r.id]));
 const highInputs=high.filter(r=>r.n>=14).map((r,id)=>({n:r.n,id,word:r.lex_word,ordered:r.family==="triangular"}));
 const large=ternaryUpper(5,highInputs);
 if(cores.length!==182 || extensions.length!==64 || extensions.some(r=>r.chosen.some(w=>w.survives)) || highInputs.length!==102 || large.length)throw Error('unexpected extensions');
 return {nineCoreAssignments:cores.length,finitePoleAssignments:sieve.out.length,flexible:sieve.flex.length,highInputs:highInputs.length,large,
   expansions:extensions.reduce((t,r)=>t+r.chosen.length,0), extensions};
}

if(require.main===module){
  const fs=require("node:fs"),[patterns,sol,shapes]=process.argv.slice(2);
  if(!shapes)throw Error("usage: node ternary-third-five.cjs L9.json solutions9.json measured-shapes.jsonl");
  const read=p=>fs.readFileSync(p,"utf8"),args=[JSON.parse(read(patterns)),JSON.parse(read(sol)),read(shapes).trim().split(/\r?\n/).map(JSON.parse)];
  process.stdout.write(JSON.stringify(checkThirdFive(...args,ternaryUpper),null,2)+"\n");
}

module.exports={rationalPlace};
