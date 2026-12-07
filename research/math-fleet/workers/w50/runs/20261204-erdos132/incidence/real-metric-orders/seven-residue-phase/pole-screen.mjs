import fs from "node:fs";import assert from "node:assert/strict";
const here=new URL("./",import.meta.url),read=f=>JSON.parse(fs.readFileSync(new URL(f,here),"utf8"));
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

function square(w,n){let D=Array.from({length:n},()=>Array(n)),k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=+w[k++];for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++)for(const [y,z,t] of [[b,c,d],[c,b,d],[d,b,c]])if(D[a][y]===D[z][t]&&D[a][z]===D[a][t]&&D[a][z]===D[y][z]&&D[a][z]===D[y][t])return[a,y,z,t];return null}
function oldMatrix(pattern,hues,F,n){let pos=0;const D=Array.from({length:n},()=>Array(n).fill(F.zero));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=hues[pattern[pos++]];
  return D;
}

function poleFilter(n,k,arr,solutions,requireSurplus=true) {
 const output=[],stats={before:0,squares:0,integral:0,diameter:0,other:0};
 const vp=x=>{x=BigInt(x);if(!x)return 1e6;let k=0;while(x%7n===0n){x/=7n;k++}return k};
 for(let i=0;i<arr.length;i++){
  const pat=arr[i];if(Math.max(...pat)+1>k+2)continue;
  for(let b=0;b<solutions[i].length;b++){
   const sol=solutions[i][b],F=exactArithmetic(pat,sol,n),hues=sol.lengths.map(F.from),D=oldMatrix(pat,hues,F,n),three=F.from(3);
   const polyIntegral=!sol.f||sol.f.every(x=>{const[a,b]=String(x).split("/");return vp(a)>=vp(b||1)});
   const candidates=new Set(hues.concat(hues.map(v=>F.div(v,three))));
   for(const base of candidates){const high=F.mul(base,three),a=hues.indexOf(base),d=hues.indexOf(high),tot=hues.length-(a!==-1)-(d!==-1);
    if(tot>k)continue;const within=x=>x===base||x===high,cs=[];
    for(let j=0;j<n;j++){const z=cs.find(c=>within(D[j][c[0]]));if(z)z.push(j);else cs.push([j])}
    if(cs.length>7||cs.some(c=>c.length>4))continue;let loc=new Map(cs.flatMap((c,j)=>c.map(v=>[v,j]))),ok=true;
    for(let j=0;j<n;j++)for(let l=0;l<j;l++)if(within(D[j][l])!==(loc.get(j)===loc.get(l)))ok=false;
    if(!ok)continue;const ct=cs.reduce((s,c)=>s+c.length*(n-c.length),0)/2;
    if(requireSurplus&&ct<=k*n)continue;stats.before++;
    if(square(pat,n)){stats.squares++;continue;}
    if(polyIntegral&&hues.filter(v=>!within(v)).some(e=>{const [ns,d]=F.values[F.div(e,base)];return ns.every(z=>vp(z)>=vp(d));})){stats.integral++;continue;}
    if(!sol.f && hues.some(x=>F.values[F.sub(x,high)][0][0]>0n)){stats.diameter++;continue;}
    output.push({n,k,word:i,branch:b,short:a,long:d,sizes:cs.map(c=>c.length),cross:ct,squares:sol.lengths});
   }
  }
 }return {stats,output}
}
const ten=read("../../../certificates/ten-residual-spectra/outsiders/finite-rotations/ten-source.json"),small=Object.fromEntries([8,9].map(n=>[n,Array.from({length:n===8?4:2},(_,i)=>read("measured-"+n+"-"+i+".json")).flat()]));
assert.deepEqual(poleFilter(10,6,ten.patterns,ten.solutions,false),read("pole-ten-receipt.json"));
for(const [n,path,r,k] of [[8,"pole-rich-eight.json",true,3],[9,"pole-rich-nine.json",true,3],[9,"pole-nine-survivors.json",false,6]]){
 const bank=small[n],raw=bank.map(x=>x[0]),models=bank.map(x=>x[1]);assert.deepEqual(poleFilter(n,k,raw,models,r),read(path));}
console.log(JSON.stringify({fullTen:0,richNine:0,richEight:2,totalNine:4}));

function abstractFits(w,n,k,rich){
 let m=Math.max(...w)+1,D=Array.from({length:n},()=>[]),id=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=w[id++];const out=[];
 for(let a=-1;a<m;a++)for(let b=-1;b<m;b++){if(a===b||m-(a>=0)-(b>=0)>k)continue;
 const inner=h=>h===a||h===b,cs=[];for(let i=0;i<n;i++){let C=cs.find(x=>inner(D[x[0]][i]));if(C)C.push(i);else cs.push([i]);}
 if(cs.length>7||cs.some(x=>x.length>4))continue;const pos=new Map(cs.flatMap((c,j)=>c.map(x=>[x,j])));let ok=true;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(inner(D[i][j])!==(pos.get(i)===pos.get(j)))ok=false;
 const cross=cs.reduce((s,c)=>s+c.length*(n-c.length),0)/2;if(ok&&(!rich||cross>k*n))out.push([a,b,cs.map(x=>x.length),cross])
 }return out;
}
for (const n of [8,9]) for (const [w,_isolated,flag] of small[n]) if(flag==="flexible"){
  assert.deepEqual(abstractFits(w,n,3,true),[]);}
const flexibleAtNine=small[9].flatMap(([w,_,flag],i)=>flag==="flexible"&&abstractFits(w,9,6,false).length?[i]:[]);
assert.deepEqual(flexibleAtNine,[124,520]);
