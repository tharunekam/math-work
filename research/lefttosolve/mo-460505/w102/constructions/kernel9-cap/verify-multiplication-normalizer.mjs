// Exact enumeration of F3-linear multiplication autotopisms of F9.
function verify() {
  const add=(a,b)=>((Math.floor(a/3)+Math.floor(b/3))%3)*3+(a%3+b%3)%3;
  const mul=(a,b)=>(((Math.floor(a/3)*Math.floor(b/3)-(a%3)*(b%3))%3+3)%3)*3+(Math.floor(a/3)*(b%3)+(a%3)*Math.floor(b/3))%3;
  const el=Array.from({length:9},(_,i)=>i), one=3, ident=el;
  const inv=a=>el.find(b=>mul(a,b)===one);
  const maps=[];
  for(let a=1;a<9;a++)for(let b=1;b<9;b++){
    const f=el.map(x=>add(mul(Math.floor(x/3)*3,a),mul((x%3)*3,b)));
    if(new Set(f).size===9) maps.push(f);
  }
  const order=f=>{let a=ident.slice();for(let n=1;n<=48;n++){a=a.map(x=>f[x]);if(a.every((x,i)=>x===i))return n;}throw Error("no order");};
  let n=0,power3=0;const rs=new Set,ls=new Set,ms=new Set,hist={};
  for(const L of maps)for(const M of maps){
    const R=el.map(x=>mul(L[x],M[one]));
    if(!el.every(w=>el.every(u=>R[mul(w,u)]===mul(L[w],M[u]))))continue;
    n++;rs.add(R.join(""));ls.add(L.join(""));ms.add(M.join(""));
    const os=[order(R),order(L),order(M)];hist[os.join(",")]=(hist[os.join(",")]||0)+1;
    if(os.every(x=>[1,3,9,27].includes(x)))power3++;
    const F=R.map(x=>mul(inv(R[one]),x));
    if(!el.every(w=>el.every(u=>F[mul(w,u)]===mul(F[w],F[u]))))throw Error("not field automorphism");
  }
  const result={linear_maps:maps.length,triples:n,distinct_R:rs.size,distinct_L:ls.size,distinct_M:ms.size,power3_triples:power3,order_hist:hist};
  if(maps.length!==48||n!==128||rs.size!==16||ls.size!==16||ms.size!==16||power3!==1)throw Error(JSON.stringify(result));
  return result;
}
console.log(JSON.stringify(verify()));
