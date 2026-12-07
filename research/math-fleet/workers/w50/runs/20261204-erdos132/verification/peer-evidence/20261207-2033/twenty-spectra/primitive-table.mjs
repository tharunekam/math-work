import {exact} from "./echelon.mjs";
export function primitiveTable(pattern, models, system, fieldOps) {
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
  function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("singular denominator");const h=gcd(a,b)*(b<0n?-1n:1n);return [a/h,b/h]}
  const zero=rat(0), one=rat(1), neg=([a,b])=>[-a,b], mul=([a,b],[c,d])=>rat(a*c,b*d);
  const add=([a,b],[c,d])=>rat(a*d+b*c,b*d), sub=(a,b)=>add(a,neg(b)), div=([a,b],[c,d])=>rat(a*d,b*c);
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const den=xs=>xs.reduce((l,v)=>lcm(l,v[1]),1n);
  const field=models.map(s=>fieldOps(pattern,s,10)), k=system.palette;
  const gen=models[0].lengths.findIndex((_,i)=>models.every(s=>Array.isArray(s.lengths[i])&&s.lengths[i][0]==="0"&&s.lengths[i][1]==="1"&&s.lengths[i].slice(2).every(v=>v==="0")));
  if(gen<0)throw Error("missing shared primitive observer distance");
  const cs=ids=>field.flatMap((f,i)=>{const [a,b]=f.values[ids[i]];return a.map(q=>rat(q,b))});
  const old=Array.from({length:k},(_,i)=>cs(field.map(f=>f.lengths[i]))), d=old[0].length;
  const G=field.map(f=>f.lengths[gen]);
  let a=field.map(f=>f.one);const powers=[];
  for(let i=0;i<=d;i++){powers.push(cs(a));a=a.map((id,j)=>field[j].mul(id,G[j]));}
  function coords(basis,x) {
    const a=x.map((v,i)=>[...basis.map(y=>y[i]),v]);
    for(let i=0;i<d;i++){const h=a.findIndex((r,j)=>j>=i&&r[i][0]!==0n);if(h<0)throw Error("coordinate rank");
      [a[h],a[i]]=[a[i],a[h]];const pivot=a[i][i];a[i]=a[i].map(y=>div(y,pivot));
      for(let j=0;j<d;j++)if(i!==j){const c=a[j][i];a[j]=a[j].map((y,l)=>sub(y,mul(c,a[i][l])));}
    }return a.map(r=>r[d]);
  }
  const basis=system.linear_basis, L=powers.map(v=>{const c=coords(basis.map(i=>old[i]),v);return old.map((_,i)=>basis.includes(i)?c[basis.indexOf(i)]:zero)});
  const polynomial=old.map(x=>coords(powers.slice(0,d),x)), minimal=[...coords(powers.slice(0,d),powers[d]).map(neg),one];
  const mon=[[],Array.from({length:k},(_,i)=>[i]),[]];
  for(let i=0;i<k;i++)for(let j=i;j<k;j++)mon[2].push([i,j]);
  const columns=mon.map(m=>new Map(m.map((h,j)=>[h.join(","),j])));
  const refs=[null,exact(k,gcd),exact(mon[2].length,gcd)];
  for(const [idx,e] of system.equations.entries()){const a=Array(mon[e.degree].length).fill(0n);for(const [vars,c] of e.target)a[columns[e.degree].get(vars.join(","))]=BigInt(c);if(!refs[e.degree].insert(a,[idx]))throw Error("Dependent source equation");}
  const list=[];
  const key=a=>a.slice().sort((i,j)=>i-j).join(",");
  const poly=()=>new Map();
  function term(p,vars,c){const z=key(vars),v=add(p.get(z)||zero,c);if(!v[0])p.delete(z);else p.set(z,v)}
  function scaled(p){const scale=den([...p.values()]);return {scale,terms:[...p].map(([v,c])=>[v?v.split(",").map(Number):[],(c[0]*(scale/c[1])).toString()])};}
  const monTimes=(a,i)=>[...Array(a).fill(0),...i];
  function solveLow(q,deg,coef,mult,out){
    const v=mon[deg].map(m=>q.get(key(m))||zero),D=den(v);
    const raw=refs[deg].solve(v.map(([n,b])=>n*(D/b)));
    for(const [i,c]of raw.combination)out.push([0,i,mult,mul(coef,rat(c,D*BigInt(raw.scale)))]);
  }
  function save(q,out,kind){
    const p=scaled(q),raw=out.map(([tag,i,vs,c])=>[tag,i,vs,mul(rat(p.scale),c)]).filter(a=>a[3][0]!==0n);
    const scale=den(raw.map(a=>a[3]));
    list.push({kind,degree:q.keys().next().value?.split(",").length??0,target:p.terms,nonzero:[],scale:scale.toString(),combination:raw.map(([tag,i,v,[n,b]])=>[tag,i,v,(n*(scale/b)).toString()])});
    return p.scale;
  }
  const pwr=[];
  for(let j=1;j<=d;j++){
    const q=poly(),out=[],small=poly();term(q,Array(j).fill(gen),one);
    for(let h=0;h<k;h++)term(q,monTimes(j-1,[h]),neg(L[j][h]));
    if(j===1){solveLow(q,1,one,[],out)}
    else{
      out.push([1,j-2,[gen],rat(1n,pwr[j-2])]);
      for(let h=0;h<k;h++){term(small,[h,gen],L[j-1][h]);term(small,[0,h],neg(L[j][h]));}
      solveLow(small,2,one,Array(j-2).fill(0),out);
    }
    pwr.push(save(q,out,"power-"+j));
  }
  function relation(coef,hue) {
    const n=coef.length-1,q=poly(),small=poly(),out=[];
    for(let j=0;j<=n;j++)term(q,monTimes(n-j,Array(j).fill(gen)),coef[j]);
    if(hue!==null){term(q,monTimes(n-1,[hue]),rat(-1));term(small,[hue],rat(-1));}
    term(small,[0],coef[0]);
    for(let j=1;j<=n;j++){
      out.push([1,j-1,Array(n-j).fill(0),div(coef[j],rat(pwr[j-1]))]);
      for(let h=0;h<k;h++)term(small,[h],mul(coef[j],L[j][h]));
    }
    solveLow(small,1,one,Array(n-1).fill(0),out);save(q,out,hue===null?"primitive-polynomial":"length-"+hue);
  }
  relation(minimal,null);polynomial.forEach((c,i)=>relation(c,i));
  const stringify=([a,b])=>b===1n?String(a):a+"/"+b;
  return {palette:k,word:system.word,generator:gen,degree:d,field_degrees:system.field_degrees,minimal:minimal.map(stringify),length_polynomials:polynomial.map(c=>c.map(stringify)),equations:list};
}
