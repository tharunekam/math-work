import fs from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
const here=new URL('./',import.meta.url),read=path=>JSON.parse(fs.readFileSync(new URL(path,here),'utf8'));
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

function gcdInt(a,b) {while(b)[a,b]=[b,a%b];return a;}
function phi(n){let a=n;let x=n;for(let q=2;q*q<=x;q++)if(x%q===0){a-=a/q;while(x%q===0)x/=q;}return x>1?a-a/x:a;}
function rotationGroup(D,F,degree) {
  const potential=[];for(let t=1;t<=8*degree*degree;t++)if(phi(t)<=2*degree)potential.push(t);
  const possible=new Set(potential),last=potential.at(-1),cached=(F.traceOrders??=new Map),groups=new Map;
  const {from,add,sub,mul,div,zero,two}=F;
  for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++){
    const h=D[i][j];if(h===zero)throw Error("coincident sites");
    if(!groups.has(h))groups.set(h,[]);groups.get(h).push([i,j]);
  }
  let order=2,nTraces=0;
  for(const [h,edges] of groups)for(let e=0;e<edges.length;e++)for(let b=0;b<e;b++){
    const [i,j]=edges[e],[k,l]=edges[b];
    const t=div(sub(add(D[j][k],D[i][l]),add(D[j][l],D[i][k])),h);
    let o=cached.get(t);
    if(o===undefined){nTraces++;let prev=two,now=t;o=0;
      for(let m=1;m<=last;m++){
        if(possible.has(m)&&now===two){o=m;break}
        const next=sub(mul(t,now),prev);prev=now;now=next;
      }cached.set(t,o);
    }
    if(!o){const [num,den]=F.values[t];return {type:"infinite",equalEdges:[[i,j],[k,l]],trace:[num.map(String),String(den)],checkedOrders:potential};}
    order=order/gcdInt(order,o)*o;
  }
  return {type:"finite",order,distinctTraces:nTraces};
}
function oldMatrix(pattern,hues,F,n){let pos=0;const D=Array.from({length:n},()=>Array(n).fill(F.zero));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=hues[pattern[pos++]];
  return D;
}
function allTen(patterns,solutions){
  return patterns.flatMap((pat,i)=>solutions[i].map((sol,branch)=>{
    const d=sol.f?sol.f.length-1:1,F=exactArithmetic(pat,sol,10),hues=sol.lengths.map(F.from),D=oldMatrix(pat,hues,F,10);
    return {word:i,branch,degree:d,...rotationGroup(D,F,d)};
  }));
}
function atEight(input){
  const rows=[];for(const m of input){
    const E=m.exact,N=E.distance_matrix.length,sites=10,d=m.polynomial?m.polynomial.length-1:1;
    const F=exactArithmetic(Array(N*(N-1)/2).fill(0),{f:m.polynomial},N);
    const h=E.actual_distance_values.map(([a,b])=>F.from(a.map(x=>x+"/"+b)));
    const M=E.distance_matrix;
    if(N-sites>20)throw Error("oversized angular search");
    for(let mask=1;mask<2**(N-sites);mask++){
      const I=[...Array(sites).keys(),...Array.from({length:N-sites},(_,i)=>i+sites).filter(i=>(mask>>(i-sites))&1)];
      const colors=new Set(I.flatMap((i,t)=>I.slice(t+1).map(j=>M[i][j])));
      if(colors.size>8)continue;
      const D=I.map(i=>I.map(j=>h[M[i][j]]));
      rows.push({word:m.word,branch:m.branch,mask,sites:I.length,labels:colors.size,...rotationGroup(D,F,d)});
    }
  }return rows;
}
function universe(m,cap){const p=m.modulus,M=x=>((x%p)+p)%p,pow=(x,n)=>{let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n>>=1}return a},div=(a,b)=>M(a)*pow(M(b),p-2)%p,S=new Map;for(let i=0;i<p;i++)S.set(i*i%p,i);let base=2;while(S.has(base))base++;let inv=pow(base,p-2),add=(a,b)=>[M(a[0]+b[0]),M(a[1]+b[1])],neg=a=>[M(-a[0]),M(-a[1])],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[M(a[0]*b[0]+base*a[1]*b[1]),M(a[0]*b[1]+a[1]*b[0])],scale=(a,k)=>[M(a[0]*k),M(a[1]*k)],row=m.matrix.map(r=>r.map(x=>m.hues[x])),a=row[0][1];let anchor=2,Y;for(;anchor<10;anchor++){let b=row[0][anchor],u=div(a+b-row[1][anchor],2),H=M(a*b-u*u);if(H){Y=[b,u,H];break}}let[b,u,H]=Y,sites=row.slice(0,10).map(r=>{let s=div(a+r[0]-r[1],2),t=div(b+r[0]-r[anchor],2);return [div(b*s-u*t,H),div(a*t-u*s,H)]});let result=new Map,checks=0,centres=0;const old=m.old.map(i=>m.hues[i]+",0");function record(X,Y,descriptor){let R=sites.map(([xx,yy])=>{let q=sub(X,[xx,0]),z=sub(Y,[yy,0]);return add(add(scale(mul(q,q),a),scale(mul(q,z),2*u)),scale(mul(z,z),b))});if(new Set([...old,...R.map(String)]).size>cap)return;const key=X+";"+Y;let item=result.get(key);if(!item){item={point:[X,Y],row:R,descriptors:[]};result.set(key,item)}item.descriptors.push(descriptor)}for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++){let e=row[i][j],f=row[i][k],s=div(e+f-row[j][k],2),H=M(e*f-s*s);if(!H)continue;let b1=div(f*(e-s),2*H),b2=div(e*(f-s),2*H),p1=[0,1].map(t=>M(sites[i][t]+b1*(sites[j][t]-sites[i][t])+b2*(sites[k][t]-sites[i][t])));centres++;record([p1[0],0],[p1[1],0],["center",i,j,k])}for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){let [x,y]=sites[i],dx=M(sites[j][0]-x),dy=M(sites[j][1]-y),vx=M(-u*dx-b*dy),vy=M(a*dx+u*dy),e=row[i][j];for(let r of m.old.map(h=>m.hues[h]))for(let s of m.old.map(h=>m.hues[h])){let t=div(r-s+e,2*e),w2=div(div(r,e)-t*t,H),v=S.has(w2)?[S.get(w2),0]:[0,S.get(w2*inv%p)];for(let v1 of [v,neg(v)]){checks++;let X=add([M(x+t*dx),0],scale(v1,vx)),Y=add([M(y+t*dy),0],scale(v1,vy));record(X,Y,["two",i,j,r,s]);}}}return {centres,form:[a,u,b],prime:p,quadratic_nonresidue:base,anchor,checks,oldRows:sites,points:[...result.values()]}}
function certifyInjections(m,bank,arithmetic) {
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
  function form(d) {let [tp,i,j,k,l]=d, e=row[i][j], [x,y]=sites[i],dx=sub(sites[j][0],x),dy=sub(sites[j][1],y);
    if(tp==="center"){let f=row[i][k],off=div(sub(add(e,f),row[j][k]),two),dd=mul(two,sub(mul(e,f),sq(off))),s=div(mul(f,sub(e,off)),dd),t=div(mul(e,sub(f,off)),dd);return base(add(x,add(mul(s,dx),mul(t,sub(sites[k][0],x)))),add(y,add(mul(s,dy),mul(t,sub(sites[k][1],y)))))}
    let r=hues[m.hues.indexOf(k)],s=hues[m.hues.indexOf(l)],t=div(add(sub(r,s),e),mul(two,e)),r2=div(sub(div(r,e),sq(t)),H),vx=sub(zero,add(mul(u,dx),mul(b,dy))),vy=add(mul(a,dx),mul(u,dy)),A=add(vx,mul(ch,vy)),cy=add(y,mul(t,dy)),ct=add(add(x,mul(t,dx)),mul(ch,cy)),b1=div(vy,A);return {c:ct,q:mul(sq(A),r2),y0:sub(cy,mul(b1,ct)),y1:b1}
  }
  const res=[],audit={points:0,descriptors:0,old_points:0,distinct_descriptor_pairs:0,identical_pairs:0,common_exact_simple_root:0,exact_double_roots:0};const cache=new Map;
  const lift = new Map();
  for(const item of bank.points){const tbar=key(item,char);let ds=[...new Map(item.descriptors.map(d=>[d.join(","),d])).values()],forms=ds.map(d=>{let ky=String(d);if(!cache.has(ky))cache.set(ky,form(d));return cache.get(ky)});
    const old=bank.oldRows.findIndex(q=>item.point[0][1]===0&&item.point[1][1]===0&&q[0]===item.point[0][0]&&q[1]===item.point[1][0]);if(old>=0){forms.unshift(base(...sites[old]));audit.old_points++}
    audit.points++;audit.descriptors+=forms.length;
    for(const f of forms){const w=mod(tbar[0]-red(f.c)),v=tbar[1],u0=mod(w*w+bank.quadratic_nonresidue*v*v),u1=mod(2*w*v);if(u0!==red(f.q)||u1!==0||mod(red(f.y0)+red(f.y1)*tbar[0])!==item.point[1][0]||mod(red(f.y1)*tbar[1])!==item.point[1][1])throw Error("descriptor reduction");
    if(!tbar[1]&&red(f.c)===tbar[0]){if(f.q!==zero){res.push(["falseDouble",item.point]);continue}audit.exact_double_roots++}}
    let known=forms.find(f=>f.q===zero)?.c;
    const f=forms[0];for(const g of forms.slice(1)){audit.distinct_descriptor_pairs++;
      if(f.c===g.c&&f.q===g.q&&f.y0===g.y0&&f.y1===g.y1){audit.identical_pairs++;continue}
      let t;if(f.c!==g.c){t=div(sub(sub(sq(g.c),g.q),sub(sq(f.c),f.q)),mul(two,sub(g.c,f.c)))}
      else if(f.y1!==g.y1){t=div(sub(f.y0,g.y0),sub(g.y1,f.y1))}
      else if(f.q===zero){t=f.c}else{res.push(["no common linear root",item.point]);continue}
      if(tbar[1]||red(t)!==tbar[0]||sq(sub(t,f.c))!==f.q||sq(sub(t,g.c))!==g.q||add(f.y0,mul(f.y1,t))!==add(g.y0,mul(g.y1,t)))res.push(["false modular identification",item.point]);else {audit.common_exact_simple_root++;known=t;}
    }
    if(known!==undefined){const Y=add(f.y0,mul(f.y1,known)),X=sub(known,mul(ch,Y));if(red(X)!==item.point[0][0]||red(Y)!==item.point[1][0]||item.point.some(q=>q[1]!==0))throw Error("lift/reduction mismatch");lift.set(JSON.stringify(item.point),[X,Y]);}
  }
  return {F,lift,sites,norm,red,false_identifications:res}
}
function capSearch(m,bank,cap,accept) {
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
 const dfs=(base,rows,allowed)=>{for(let t=0;t<allowed.length;t++){const i=allowed[t],add=colors[i].concat(rows.map(j=>pair[j][i]));const newfreq=new Map(base);for(const k of add){newfreq.set(k,(newfreq.get(k)||0)+1);if(newfreq.size>cap)break}if(newfreq.size>cap)continue;const next=rows.concat(i),n=10+next.length,r=[...newfreq.values()].filter(x=>x<=n).length,key=n+"_"+r;histogram[key]=(histogram[key]||0)+1;accept(next,vertices,newfreq,values);
 if(!best[n]||r<best[n].r){best[n]={r,rows:next,counts:[...newfreq.values()].sort((x,y)=>x-y)}}if(n>max.n)max={n,rows:next};for(const v of next)valid.add(v);
 const rem=[];for(let v=t+1;v<allowed.length;v++){const j=allowed[v];let s=new Set(newfreq.keys());for(const h of colors[j]){s.add(h);if(s.size>cap)break}if(s.size>cap)continue;for(const x of next){s.add(pair[x][j]);if(s.size>cap)break}if(s.size<=cap)rem.push(j)}if(rem.length)dfs(newfreq,next,rem)
 }};dfs(start,[],vertices.map((_,i)=>i));return {word:m.word,branch:m.branch,prime:p,cap,extra:vertices.length,valid:valid.size,branches:Object.values(histogram).reduce((a,b)=>a+b,0),histogram,best,max}}


function finiteNine(models){
 const reports=[];for(const m of models){
 const bank=universe(m,9),B=certifyInjections(m,bank,exactArithmetic);if(B.false_identifications.length)throw Error("unexpected quadratic collision");
 const siteList=bank.points.filter(u=>!bank.oldRows.some(v=>!u.point[0][1]&&!u.point[1][1]&&u.point[0][0]===v[0]&&u.point[1][0]===v[1]));const points=B.sites.concat(siteList.map(q=>B.lift.get(JSON.stringify(q.point))));
 const ds=new Map;
 function dist(i,j){if(i>j)[i,j]=[j,i];const k=i*points.length+j;if(ds.has(k))return ds.get(k);const a=points[i],b=points[j],v=B.norm(B.F.sub(a[0],b[0]),B.F.sub(a[1],b[1]));ds.set(k,v);return v}
 const profiles=[];
 capSearch(m,bank,9,(next,vertices,modfreq,values)=>{
   if(siteList[next[0]]!==vertices[next[0]])throw Error("vertex order mismatch");
   const I=[...Array(10).keys(),...next.map(x=>x+10)];
   if(I.some(i=>!points[i])){profiles.push([next,"quadratic"]);return;}
   const D=I.map(i=>I.map(j=>dist(i,j))),dists=new Map;
   for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++)dists.set(D[i][j],(dists.get(D[i][j])||0)+1);
   const seen=new Set;
   for(const [v,count] of dists){const z=B.red(v)+",0";if(seen.has(z)||modfreq.get(values.get(z))!==count)throw Error("collapsed length on nine-support");seen.add(z);}
   if(dists.size!==modfreq.size||dists.size>9)throw Error("false support");
   const out=rotationGroup(D,B.F,m.monic.length);
   if(out.type==="finite")profiles.push([next,out.order]);else profiles.push([next,"infinite",out.equalEdges,out.trace]);
 });
 reports.push({word:m.word,branch:m.branch,profiles});
 }
 return reports;
}
const models=read('../nine-labels/inputs.json'), manifest=read('nine-rotation-manifest.json');
const reports=finiteNine(models);
assert.equal(reports.length,manifest.models.length);
for (let i=0;i<reports.length;i++) {
  const doc=JSON.stringify(reports[i]);
  assert.equal(createHash('sha256').update(doc).digest('hex'),manifest.models[i].sha256);
  if(process.argv[2]) {fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/case-'+reports[i].word+'-'+reports[i].branch+'.json',doc+'\n');}
}
console.log(JSON.stringify(manifest.by_sites));
