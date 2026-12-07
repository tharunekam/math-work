// Affine coordinate arithmetic from W50 checks/independent_field_candidates.mjs.
export function exactArithmetic(pattern, solution, sites) {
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
