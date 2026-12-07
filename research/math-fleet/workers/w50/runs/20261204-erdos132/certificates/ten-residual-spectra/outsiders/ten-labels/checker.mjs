import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));

function exactArithmetic(pattern, solution, sites) {
  if (pattern.length !== sites*(sites-1)/2) throw Error("incorrect edge-word length");
  // Elements of the number field are interned coefficient vectors divided by a positive integer.
  const gcd = (a,b) => { a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; };
  function fraction(n,d=1n) {
    if(!d) throw Error("zero denominator");
    if(!n) return [0n,1n];
    const g=gcd(n,d)*(d<0n?-1n:1n);
    return [n/g,d/g];
  }
  function read(s){const p=String(s).split("/");return fraction(BigInt(p[0]),BigInt(p[1]||1));}
  const fmul=(x,y)=>fraction(x[0]*y[0],x[1]*y[1]);
  const fsub=(x,y)=>fraction(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
  const fdiv=(x,y)=>fraction(x[0]*y[1],x[1]*y[0]);
  // The irreducible input polynomial is monic and given constant coefficient first.
  const poly=solution.f?solution.f.map(read):[[0n,1n],[1n,1n]],d=poly.length-1;
  const basis=Array(d).fill(0n),values=[],pool=new Map(),sumCache=new Map(),mulCache=new Map(),negCache=new Map(),invCache=new Map();
  function intern(a,b=1n) {
    if(!b) throw Error("division by zero");
    let g=b; for(const v of a) g=gcd(g,v);
    g=b<0n?-g:g;
    const n=a.map(v=>v/g),den=b/g,key=n.join(",")+"/"+den;
    if(pool.has(key))return pool.get(key);
    const id=values.length;pool.set(key,id);values.push([n,den]);return id;
  }
  function from(v) {
    const a=(Array.isArray(v)?v:[v]).map(read);
    let den=1n;
    for(const item of a)den=den/gcd(den,item[1])*item[1];
    const n=[...basis];for(let i=0;i<a.length;i++)n[i]=a[i][0]*(den/a[i][1]);
    return intern(n,den);
  }
  const zero=from("0"),one=from("1"),half=from("1/2"),two=from("2");
  const key=(i,j)=>i<=j?i+","+j:j+","+i;
  function add(i,j) {
    if(i===zero)return j;if(j===zero)return i;const k=key(i,j);
    if(sumCache.has(k))return sumCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];
    const v=intern(a.map((n,t)=>n*e+c[t]*b),b*e);
    sumCache.set(k,v);return v;
  }
  function neg(i) {
    if(!negCache.has(i)){let [a,b]=values[i];const v=intern(a.map(x=>-x),b);negCache.set(i,v);negCache.set(v,i);}
    return negCache.get(i);
  }
  const sub=(i,j)=>add(i,neg(j));
  function mul(i,j) {
    if(i===zero||j===zero)return zero;if(i===one)return j;if(j===one)return i;
    const k=key(i,j);if(mulCache.has(k))return mulCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];let den=b*e;
    const n=Array(2*d-1).fill(0n);
    for(let u=0;u<d;u++)for(let v=0;v<d;v++)n[u+v]+=a[u]*c[v];
    for(let t=n.length-1;t>=d;t--){
      if(!n[t])continue;const top=n[t];
      let l=1n;for(let u=0;u<d;u++)l=l/gcd(l,poly[u][1])*poly[u][1];
      if(l!==1n){for(let u=0;u<t;u++)n[u]*=l;den*=l;}
      for(let u=0;u<d;u++)n[t-d+u]-=top*poly[u][0]*(l/poly[u][1]);
      n[t]=0n;
    }
    const v=intern(n.slice(0,d),den);mulCache.set(k,v);return v;
  }
  // Inversion solves the multiplication matrix over Q, then checks the product in the field.
  function inv(i) {
    if(i===zero) throw Error("singular element");
    if(invCache.has(i))return invCache.get(i);
    const mat=Array.from({length:d},(_,r)=>Array.from({length:d+1},(_,j)=>[r===0&&j===d?1n:0n,1n]));
    for(let c=0;c<d;c++){
      const v=[...basis];v[c]=1n;
      const [num,den]=values[mul(i,intern(v))];
      for(let r=0;r<d;r++)mat[r][c]=fraction(num[r],den);
    }
    for(let c=0;c<d;c++) {
      let r=c;while(r<d&&!mat[r][c][0])r++;
      if(r===d)throw Error("singular polynomial basis");
      [mat[r],mat[c]]=[mat[c],mat[r]];
      const pivot=mat[c][c];for(let t=c;t<=d;t++)mat[c][t]=fdiv(mat[c][t],pivot);
      for(let j=0;j<d;j++)if(j!==c){const scale=mat[j][c];for(let u=c;u<=d;u++)mat[j][u]=fsub(mat[j][u],fmul(scale,mat[c][u]));}
    }
    const v=from(mat.map(row=>row[d].join("/")));
    if(mul(i,v)!==one)throw Error("inverse check");
    invCache.set(i,v);return v;
  }
  const div=(i,j)=>mul(i,inv(j));
  return {from,add,sub,mul,div,zero,one,two,values};
}
function anchoredTen(m,cap){const p=m.modulus,M=x=>((x%p)+p)%p,pow=(x,n)=>{let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n>>=1}return a},div=(a,b)=>M(a)*pow(M(b),p-2)%p,S=new Map;for(let i=0;i<p;i++)S.set(i*i%p,i);let base=2;while(S.has(base))base++;let inv=pow(base,p-2),add=(a,b)=>[M(a[0]+b[0]),M(a[1]+b[1])],neg=a=>[M(-a[0]),M(-a[1])],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[M(a[0]*b[0]+base*a[1]*b[1]),M(a[0]*b[1]+a[1]*b[0])],scale=(a,k)=>[M(a[0]*k),M(a[1]*k)],row=m.matrix.map(r=>r.map(x=>m.hues[x])),a=row[0][1];let anchor=2,Y;for(;anchor<10;anchor++){let b=row[0][anchor],u=div(a+b-row[1][anchor],2),H=M(a*b-u*u);if(H){Y=[b,u,H];break}}let[b,u,H]=Y,sites=row.slice(0,10).map(r=>{let s=div(a+r[0]-r[1],2),t=div(b+r[0]-r[anchor],2);return [div(b*s-u*t,H),div(a*t-u*s,H)]});let result=new Map,checks=0,centres=0,intersections=0,axisRoots=0,axisClass=[];const old=m.old.map(i=>m.hues[i]+",0");function record(X,Y,descriptor){let R=sites.map(([xx,yy])=>{let q=sub(X,[xx,0]),z=sub(Y,[yy,0]);return add(add(scale(mul(q,q),a),scale(mul(q,z),2*u)),scale(mul(z,z),b))});if(new Set([...old,...R.map(String)]).size>cap)return;const key=X+";"+Y;let item=result.get(key);if(!item){item={point:[X,Y],row:R,descriptors:[]};result.set(key,item)}item.descriptors.push(descriptor)}for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++){let e=row[i][j],f=row[i][k],s=div(e+f-row[j][k],2),H=M(e*f-s*s);if(!H)continue;let b1=div(f*(e-s),2*H),b2=div(e*(f-s),2*H),p1=[0,1].map(t=>M(sites[i][t]+b1*(sites[j][t]-sites[i][t])+b2*(sites[k][t]-sites[i][t])));centres++;record([p1[0],0],[p1[1],0],["center",i,j,k])}if(m.old.length===5){
    const dot=(x,y)=>M(x[0]*M(a*y[0]+u*y[1])+x[1]*M(u*y[0]+b*y[1])),minus=(x,y)=>x.map((e,i)=>M(e-y[i])),mid=(x,y)=>x.map((e,i)=>div(e+y[i],2)),plusTimes=(x,t,y)=>x.map((e,i)=>M(e+t*y[i]));
    let pairs=[],blocks=new Map;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){const d=minus(sites[j],sites[i]),L=[M(a*d[0]+u*d[1]),M(u*d[0]+b*d[1])],C=mid(sites[i],sites[j]),v=[M(-L[1]),L[0]],w=M(L[0]*C[0]+L[1]*C[1]),den=L[0]||L[1],key=[...L,w].map(x=>div(x,den)).join(",");const e={i,j,d,L,w,C,v,key};pairs.push(e);if(!blocks.has(key))blocks.set(key,[]);blocks.get(key).push(e)}
    for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++){const e=pairs[i],f=pairs[j],D=M(e.L[0]*f.L[1]-e.L[1]*f.L[0]);if(!D)continue;const X=div(e.w*f.L[1]-e.L[1]*f.w,D),Y=div(e.L[0]*f.w-e.w*f.L[0],D);intersections++;record([X,0],[Y,0],["bisectors",e.i,e.j,f.i,f.j])}
    for(const es of blocks.values()){if(es.length<4)continue;const e=es[0];axisClass.push([e.i,e.j,es.map(f=>[f.i,f.j])]);for(let k=0;k<10;k++){let v2=dot(e.v,e.v),foot=plusTimes(e.C,div(dot(minus(sites[k],e.C),e.v),v2),e.v),diff=minus(foot,sites[k]);for(let r of m.old.map(h=>m.hues[h])){let w2=div(r-dot(diff,diff),v2),v=S.has(w2)?[S.get(w2),0]:[0,S.get(w2*inv%p)];for(const W of [v,neg(v)]){axisRoots++;record(add([foot[0],0],scale(W,e.v[0])),add([foot[1],0],scale(W,e.v[1])),["axisPin",e.i,e.j,k,r])}}}}
  }
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){let [x,y]=sites[i],dx=M(sites[j][0]-x),dy=M(sites[j][1]-y),vx=M(-u*dx-b*dy),vy=M(a*dx+u*dy),e=row[i][j];for(let r of m.old.map(h=>m.hues[h]))for(let s of m.old.map(h=>m.hues[h])){let t=div(r-s+e,2*e),w2=div(div(r,e)-t*t,H),v=S.has(w2)?[S.get(w2),0]:[0,S.get(w2*inv%p)];for(let v1 of [v,neg(v)]){checks++;let X=add([M(x+t*dx),0],scale(v1,vx)),Y=add([M(y+t*dy),0],scale(v1,vy));record(X,Y,["two",i,j,r,s]);}}}return {intersections,axisRoots,axisClass,centres,form:[a,u,b],prime:p,quadratic_nonresidue:base,anchor,checks,oldRows:sites,points:[...result.values()]}}
function certifyTenInjections(m,bank,arithmetic) {
  const n=10, pattern=m.matrix.slice(0,n).flatMap((r,i)=>r.slice(i+1,n));
  const F=arithmetic(pattern,{f:[...m.monic,"1"]},n),{from,add,sub,mul,div,zero,one,two,values}=F,sq=x=>mul(x,x);
  const p=m.modulus,zeta=BigInt(m.root),P=BigInt(p),mod=x=>(x%p+p)%p;
  function pow(x,t){let y=1;for(;t;t>>=1,x=x*x%p)if(t%2)y=y*x%p;return y}
  function red(x) {const [nn,den]=values[x];const d=Number(den%P);if(!d)throw Error("nonintegral denominator");let a=0n;for(const z of [...nn].reverse())a=(a*zeta+z)%P;return mod(Number(a)*pow(d,p-2))}
  const hues=m.actual_integer_hues.map(from),row=m.matrix.slice(0,n).map(r=>r.slice(0,n).map(q=>hues[q])),a=row[0][1],anchor=bank.anchor,b=row[0][anchor],u=div(sub(add(a,b),row[1][anchor]),two),H=sub(mul(a,b),sq(u));
  const sites=row.map(r=>{const s=div(sub(add(a,r[0]),r[1]),two),t=div(sub(add(b,r[0]),r[anchor]),two);return [div(sub(mul(b,s),mul(u,t)),H),div(sub(mul(a,t),mul(u,s)),H)]});
  if(sites.some((x,i)=>String(x.map(red))!==String(bank.oldRows[i])))throw Error("old chart");
  if(hues.some((h,i)=>red(h)!==m.hues[i]))throw Error("old hue reduction");
  const norm=(x,y)=>add(add(mul(a,sq(x)),mul(mul(two,u),mul(x,y))),mul(b,sq(y)));
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(norm(sub(sites[i][0],sites[j][0]),sub(sites[i][1],sites[j][1]))!==row[i][j])throw Error("exact old geometry");
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const e=row[i][j],f=row[i][k],off=div(sub(add(e,f),row[j][k]),two),G=sub(mul(e,f),sq(off));if((G===zero)!==(red(G)===0))throw Error("collapsed circumcentre frame")}
  let char=0;const addmod=(x,y)=>[mod(x[0]+y[0]),mod(x[1]+y[1])];
  const tans=Array.from({length:10},(_,i)=>Array.from({length:i},(_,j)=>{let dx=sub(sites[j][0],sites[i][0]),dy=sub(sites[j][1],sites[i][1]);return [sub(zero,add(mul(u,dx),mul(b,dy))),add(mul(a,dx),mul(u,dy))]})).flat();
  const key=(entry,c)=>[0,1].map(k=>mod(entry.point[0][k]+c*entry.point[1][k]));while(tans.some(([v,w])=>mod(red(v)+char*red(w))===0)||new Set(bank.points.map(e=>String(key(e,char)))).size!==bank.points.length){char++;if(char>p)throw Error("no separating form")}
  const ch=from(char);
  function base(X,Y){return {c:add(X,mul(ch,Y)),q:zero,y0:Y,y1:zero}}
  const dot=(x,y)=>add(add(mul(a,mul(x[0],y[0])),mul(u,add(mul(x[0],y[1]),mul(x[1],y[0])))),mul(b,mul(x[1],y[1])));
  const minus=(x,y)=>x.map((v,i)=>sub(v,y[i])),plusTimes=(x,t,y)=>x.map((v,i)=>add(v,mul(t,y[i])));
  function bisect(i,j){const d=minus(sites[j],sites[i]),L=[add(mul(a,d[0]),mul(u,d[1])),add(mul(u,d[0]),mul(b,d[1]))],mid=sites[i].map((v,t)=>div(add(v,sites[j][t]),two)),w=add(mul(L[0],mid[0]),mul(L[1],mid[1]));return{L,mid,w,v:[sub(zero,L[1]),L[0]]}}
  function asRoot(foot,v,w2){let A=add(v[0],mul(ch,v[1])),ct=add(foot[0],mul(ch,foot[1])),b1=div(v[1],A);return {c:ct,q:mul(sq(A),w2),y0:sub(foot[1],mul(b1,ct)),y1:b1}}
  if(m.old.length===5){let lines=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)lines.push(bisect(i,j));for(let i=0;i<45;i++)for(let j=i+1;j<45;j++){
    let e=lines[i],f=lines[j],D=sub(mul(e.L[0],f.L[1]),mul(e.L[1],f.L[0]));if((D===zero)!==(red(D)===0))throw Error("parallel bisectors collapse");
    if(D===zero){let N=sub(mul(e.w,f.L[0]),mul(f.w,e.L[0])),N1=sub(mul(e.w,f.L[1]),mul(f.w,e.L[1]));if((N===zero&&N1===zero)!==(red(N)===0&&red(N1)===0))throw Error("coincident bisectors collapse")}}}
  function form(d) {let [tp,i,j,k,l]=d, e=row[i][j], [x,y]=sites[i],dx=sub(sites[j][0],x),dy=sub(sites[j][1],y);
    if(tp==="bisectors"){let E=bisect(i,j),G=bisect(k,l),D=sub(mul(E.L[0],G.L[1]),mul(E.L[1],G.L[0]));return base(div(sub(mul(E.w,G.L[1]),mul(E.L[1],G.w)),D),div(sub(mul(E.L[0],G.w),mul(E.w,G.L[0])),D))}
    if(tp==="axisPin"){const E=bisect(i,j),vv=dot(E.v,E.v),w0=div(dot(minus(sites[k],E.mid),E.v),vv),foot=plusTimes(E.mid,w0,E.v),x=minus(foot,sites[k]);return asRoot(foot,E.v,div(sub(hues[m.hues.indexOf(l)],dot(x,x)),vv))}
    if(tp==="center"){let f=row[i][k],off=div(sub(add(e,f),row[j][k]),two),dd=mul(two,sub(mul(e,f),sq(off))),s=div(mul(f,sub(e,off)),dd),t=div(mul(e,sub(f,off)),dd);return base(add(x,add(mul(s,dx),mul(t,sub(sites[k][0],x)))),add(y,add(mul(s,dy),mul(t,sub(sites[k][1],y)))))}
    let r=hues[m.hues.indexOf(k)],s=hues[m.hues.indexOf(l)],t=div(add(sub(r,s),e),mul(two,e)),r2=div(sub(div(r,e),sq(t)),H),vx=sub(zero,add(mul(u,dx),mul(b,dy))),vy=add(mul(a,dx),mul(u,dy)),A=add(vx,mul(ch,vy)),cy=add(y,mul(t,dy)),ct=add(add(x,mul(t,dx)),mul(ch,cy)),b1=div(vy,A);return {c:ct,q:mul(sq(A),r2),y0:sub(cy,mul(b1,ct)),y1:b1}
  }
  const res=[],audit={points:0,descriptors:0,old_points:0,distinct_descriptor_pairs:0,identical_pairs:0,common_exact_simple_root:0,exact_double_roots:0};const cache=new Map;
  for(const item of bank.points){const tbar=key(item,char);let ds=[...new Map(item.descriptors.map(d=>[d.join(","),d])).values()],forms=ds.map(d=>{let ky=String(d);if(!cache.has(ky))cache.set(ky,form(d));return cache.get(ky)});
    const old=bank.oldRows.findIndex(q=>item.point[0][1]===0&&item.point[1][1]===0&&q[0]===item.point[0][0]&&q[1]===item.point[1][0]);if(old>=0){forms.unshift(base(...sites[old]));audit.old_points++}
    audit.points++;audit.descriptors+=forms.length;
    for(const f of forms){const w=mod(tbar[0]-red(f.c)),v=tbar[1],u0=mod(w*w+bank.quadratic_nonresidue*v*v),u1=mod(2*w*v);if(u0!==red(f.q)||u1!==0||mod(red(f.y0)+red(f.y1)*tbar[0])!==item.point[1][0]||mod(red(f.y1)*tbar[1])!==item.point[1][1])throw Error("descriptor reduction");
    if(!tbar[1]&&red(f.c)===tbar[0]){if(f.q!==zero){res.push(["falseDouble",item.point]);continue}audit.exact_double_roots++}}
    const f=forms[0];for(const g of forms.slice(1)){audit.distinct_descriptor_pairs++;
      if(f.c===g.c&&f.q===g.q&&f.y0===g.y0&&f.y1===g.y1){audit.identical_pairs++;continue}
      let t;if(f.c!==g.c){t=div(sub(sub(sq(g.c),g.q),sub(sq(f.c),f.q)),mul(two,sub(g.c,f.c)))}
      else if(f.y1!==g.y1){t=div(sub(f.y0,g.y0),sub(g.y1,f.y1))}
      else if(f.q===zero){t=f.c}else{res.push(["no common linear root",item.point]);continue}
      if(tbar[1]||red(t)!==tbar[0]||sq(sub(t,f.c))!==f.q||sq(sub(t,g.c))!==g.q||add(f.y0,mul(f.y1,t))!==add(g.y0,mul(g.y1,t)))res.push(["false modular identification",item.point]);else audit.common_exact_simple_root++;
    }
  }
  return {word:m.word,branch:m.branch,prime:p,root:m.root,separating_linear_form:char,audit,false_identifications:res}
}
function capSearch(m,bank,cap) {
 const p=bank.prime, z=bank.quadratic_nonresidue, mod=x=>(x%p+p)%p;
 const times=(x,y)=>[mod(x[0]*y[0]+z*x[1]*y[1]),mod(x[0]*y[1]+x[1]*y[0])];
 const minus=(x,y)=>[mod(x[0]-y[0]),mod(x[1]-y[1])];
 const [a,u,b]=bank.form, old=bank.oldRows.map(q=>q+"");
 const vertices=bank.points.filter(q=>!old.includes(q.point.map(z=>z[0]).join(","))||q.point.some(z=>z[1]!==0));
 const values=new Map(),id=x=>{const q=x.toString();if(!values.has(q))values.set(q,values.size);return values.get(q)};
 const colors=vertices.map(v=>v.row.map(id)),pair=vertices.map((v,i)=>vertices.map(w=>{
 let x=minus(v.point[0],w.point[0]),y=minus(v.point[1],w.point[1]),xx=times(x,x),xy=times(x,y),yy=times(y,y);
 return id([0,1].map(k=>mod(a*xx[k]+2*u*xy[k]+b*yy[k])))}));
 const histogram={},examples={},histograms={},best={},valid=new Set();let max={n:10};
 const start=new Map;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){let k=id([m.hues[m.matrix[i][j]],0]);start.set(k,(start.get(k)||0)+1)}
 const dfs=(base,rows,allowed)=>{for(let t=0;t<allowed.length;t++){const i=allowed[t],add=colors[i].concat(rows.map(j=>pair[j][i]));const newfreq=new Map(base);for(const k of add){newfreq.set(k,(newfreq.get(k)||0)+1);if(newfreq.size>cap)break}if(newfreq.size>cap)continue;const next=rows.concat(i),n=10+next.length,r=[...newfreq.values()].filter(x=>x<=n).length,key=n+"_"+r;histogram[key]=(histogram[key]||0)+1;
 if(!best[n]||r<best[n].r){best[n]={r,rows:next,counts:[...newfreq.values()].sort((x,y)=>x-y)}}if(n>max.n)max={n,rows:next};for(const v of next)valid.add(v);
 const rem=[];for(let v=t+1;v<allowed.length;v++){const j=allowed[v];let s=new Set(newfreq.keys());for(const h of colors[j]){s.add(h);if(s.size>cap)break}if(s.size>cap)continue;for(const x of next){s.add(pair[x][j]);if(s.size>cap)break}if(s.size<=cap)rem.push(j)}if(rem.length)dfs(newfreq,next,rem)
 }};dfs(start,[],vertices.map((_,i)=>i));return {word:m.word,branch:m.branch,prime:p,cap,extra:vertices.length,valid:valid.size,branches:Object.values(histogram).reduce((a,b)=>a+b,0),histogram,best,max}}

function mixedFree(m,bank) {
 const p=bank.prime,nu=bank.quadratic_nonresidue,mod=x=>(x%p+p)%p,sc=(x,k)=>mod((x%p)*k)+p*mod(Math.floor(x/p)*k),ad=(x,y)=>mod(x%p+y%p)+p*mod(Math.floor(x/p)+Math.floor(y/p)),su=(x,y)=>ad(x,sc(y,-1)),mu=(x,y)=>{let a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);return mod(a*c+nu*b*d)+p*mod(a*d+b*c)},sq=x=>mu(x,x);
 const roots=new Map;for(let i=0;i<p;i++)roots.set(i*i%p,i);
 const pow=(x,t)=>{let y=1;for(;t;t>>=1,x=x*x%p)if(t%2)y=y*x%p;return y}, inv=x=>{let a=x%p,b=Math.floor(x/p),c=pow(mod(a*a-nu*b*b),p-2);return mod(a*c)+p*mod(-b*c)},dv=(x,y)=>mu(x,inv(y)), half=pow(2,p-2);
 const rt=x=>{let a=x%p,b=Math.floor(x/p);if(!b)return roots.has(a)?roots.get(a):p*roots.get(mod(a*pow(nu,p-2)));let norm=mod(a*a-nu*b*b);if(!roots.has(norm))return -1;let z=roots.get(norm);for(let r of [z,p-z]){let h=mod((a+r)*half);if(h&&roots.has(h)){let v=roots.get(h);return v+p*mod(b*pow(2*v,p-2))}}throw Error("quadratic square root")};
 let N=p;while(rt(N)>=0)N++;let iN=inv(N);const q=(x=>[x,0]),A=(x,y)=>[ad(x[0],y[0]),ad(x[1],y[1])],S=(x,y)=>[su(x[0],y[0]),su(x[1],y[1])],M=(x,y)=>[ad(mu(x[0],y[0]),mu(N,mu(x[1],y[1]))),ad(mu(x[0],y[1]),mu(x[1],y[0]))],T=(x,k)=>[mu(x[0],k),mu(x[1],k)],sqrt4=x=>{let v=rt(x),res=v>=0?[v,0]:[0,rt(mu(x,iN))];if(String(M(res,res))!==String(q(x)))throw Error("quartic square root");return res},key=x=>String(x);
 const [a,u,b]=bank.form,form=(X,Y)=>A(A(T(M(X,X),a),T(M(X,Y),mod(2*u))),T(M(Y,Y),b)),dist=(x,y)=>form(S(x[0],y[0]),S(x[1],y[1])),cart=(q0)=>q0.map(q),old=bank.oldRows.map(cart),oldSites=new Set(old.map(String)),oldH=m.old.map(i=>m.hues[i]),oldSet=new Set(oldH.map(x=>key(q(x)))),obs=bank.points.map(z=>({point:z.point.map(v=>q(v[0]+p*v[1])),row:z.row.map(v=>q(v[0]+p*v[1]))})).filter(z=>!oldSites.has(String(z.point)));
 const dot=(x,y)=>mod(x[0]*mod(a*y[0]+u*y[1])+x[1]*mod(u*y[0]+b*y[1])),sub=(x,y)=>x.map((u,i)=>mod(u-y[i])),P=(x,t,v)=>x.map((u,i)=>mod(u+t*v[i]));
 const X=bank.oldRows,cen=[0,1].map(k=>mod(X.reduce((t,z)=>t+z[k],0)*pow(10,p-2)));
 const axes=bank.axisClass.filter(e=>e[2].length===5).map(([i,j])=>{let v0=sub(X[i],X[j]),v=[mod(-u*v0[0]-b*v0[1]),mod(a*v0[0]+u*v0[1])],v2=dot(v,v);return {v,v2}});
 const report={word:m.word,anchored:obs.length,axes:axes.length,old_only:0,roots_tested:0,nonzero_accepted:0,zero_accepted:0,palette_collapses:0,families:0,max_image:0,one_anchor_accounts:[],troubles:[]};let configs=[];
 for(let ii=0;ii<obs.length;ii++){let anchor=obs[ii],fresh=[...new Set(anchor.row.map(z=>z[0]).filter(x=>!oldSet.has(key(q(x)))))];if(!fresh.length){report.old_only++;continue}let f=fresh.find(x=>Math.floor(x/p))??fresh[0],roots4=new Map();
   for(const {v,v2} of axes)for(const site of X){let w0=mod(dot(sub(site,cen),v)*pow(v2,p-2)),foot=P(cen,w0,v),d=sub(foot,site),t=sqrt4(mu(su(f,dot(d,d)),pow(v2,p-2)));for(const W of [t,T(t,p-1)]){report.roots_tested++;let pt=foot.map((e,k)=>A(q(e),T(W,v[k]))),row=old.map(z=>dist(pt,z)),pal=[...new Set([...oldSet,...row.map(key)])].sort();if(!anchor.row.every(z=>pal.includes(key(z)))||!pal.includes(key(dist(pt,anchor.point))))continue;let rad=dist(pt,cart(cen)),grp=key(rad)+";"+row.map(key).sort().join("|");if(!roots4.has(grp))roots4.set(grp,{pal,free:new Map});roots4.get(grp).free.set(String(pt),pt)}}
   for(const {pal,free} of roots4.values()){report.families++;if(pal.includes("0,0")){report.zero_accepted++;report.troubles.push([ii,pal,free.size])}else report.nonzero_accepted++;if(pal.length<10)report.palette_collapses++;
    const allowed=new Set(pal),js=obs.map((z,i)=>[z,i]).filter(([w,j])=>w.row.every(x=>allowed.has(key(x)))&&(j===ii||allowed.has(key(dist(anchor.point,w.point))))).map(e=>e[1]);
    configs.push({anchor:ii,palette:pal,free:[...free.values()],allowed_finite:js});
   }
 }
 return {report,configs,finite:obs,old,dist,form,cen,cart,axes}
}
function mixedSubsets(m,b,calculate) {const z=calculate(m,b),h={},peaks={},branches=[],key=String;for(const cfg of z.configs){const pal=new Set(cfg.palette);if(pal.has("0,0"))throw Error("projection admits singular point");let all=new Map();
   const put=(x,type)=>{let k=key(x);if(!all.has(k))all.set(k,{x,free:false});if(type==="free")all.get(k).free=true};for(const j of cfg.allowed_finite)put(z.finite[j].point,"finite");for(const p of cfg.free)put(p,"free");
   const a=z.finite[cfg.anchor].point;all.delete(key(a));for(const p of z.old)all.delete(key(p));const rest=[...all.values()],oldAndAnchor=z.old.concat([a]),f0=new Map(),inc=(F,k)=>F.set(k,(F.get(k)||0)+1);for(let i=0;i<11;i++)for(let j=0;j<i;j++)inc(f0,key(z.dist(oldAndAnchor[i],oldAndAnchor[j])));
   if([...f0.keys()].some(k=>!pal.has(k)))throw Error("bad seed");let visited=0,top=0;const rec=(n,sites,f,free,nxt)=>{for(let i=0;i<nxt.length;i++){let row=nxt[i],edges=sites.map(q=>key(z.dist(q,row.x)));if(!edges.every(k=>pal.has(k)))continue;const newf=new Map(f);for(const e of edges)inc(newf,e);const any=free||row.free;if(any){visited++;let r=[...newf.values()].filter(v=>v<=n+1).length,k=(n+1)+"_"+r;h[k]=(h[k]||0)+1;top=Math.max(top,n+1);if(!peaks[n+1]||r<peaks[n+1].r)peaks[n+1]={r,counts:[...newf.values()].sort((a,b)=>a-b)}}rec(n+1,[...sites,row.x],newf,any,nxt.slice(i+1))}};rec(11,oldAndAnchor,f0,false,rest);branches.push([cfg.anchor,all.size,visited,top]);}
  return {word:m.word,qualified_local_families:z.report.families,zero_palette:z.report.zero_accepted,projected_histogram:h,best:peaks,branches}}

const expected=read("ten-verified.json"),models=read("../nine-labels/inputs.json");
const banks=models.map(m=>anchoredTen(m,10));
const anchored=models.map((m,i)=>{const b=banks[i],field=certifyTenInjections(m,b,exactArithmetic);if(field.false_identifications.length)throw Error("quadratic collision");return {word:m.word,branch:m.branch,field,perpendicular_intersections:b.intersections,axis_roots:b.axisRoots,axis_classes:b.axisClass,counts:capSearch(m,b,10)}});
const mixed=[10,16].map(i=>mixedSubsets(models[i],banks[i],mixedFree));
if(JSON.stringify({anchored,mixed})!==JSON.stringify(expected))throw Error("record differs from signed answer");
console.log(JSON.stringify({words:20,coordinate_branches:anchored.length,retained_anchored_points:anchored.reduce((t,z)=>t+z.field.audit.points,0),nonempty_anchored_subsets:anchored.reduce((t,z)=>t+z.counts.branches,0),mixed_families:mixed.map(x=>x.qualified_local_families),max_anchored:Math.max(...anchored.map(x=>x.counts.max.n)),zero_in_final_mixed_palettes:mixed.map(x=>x.zero_palette)}));
