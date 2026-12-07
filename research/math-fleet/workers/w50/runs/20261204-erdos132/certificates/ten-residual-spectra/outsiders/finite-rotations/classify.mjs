import fs from "node:fs";
import assert from "node:assert/strict";
const root=new URL("./",import.meta.url);
const read=path=>JSON.parse(fs.readFileSync(new URL(path,root),"utf8"));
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
  const possible=new Set(potential),last=potential.at(-1),cached=new Map,groups=new Map;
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
const primary=read("ten-source.json"), full=allTen(primary.patterns,primary.solutions);
assert.deepEqual(full,read("ten-rotations.json"));
const old=fs.readdirSync(new URL("../eight-labels/",root)).filter(n=>/^case-.*\.json$/.test(n)).sort().map(n=>read("../eight-labels/"+n));
assert.deepEqual(atEight(old),read("eight-rotation-supports.json"));
console.log(JSON.stringify({ten:full.length,finite:full.filter(r=>r.type==="finite").length,extensions:atEight(old).length}));
