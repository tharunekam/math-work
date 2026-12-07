// Independent exact modular replay; no Lean acceptance is implied.
function replay() {
  let pairs=0, chains=0, factorChecks=0, forbidden=0, synthetic=0;
  let seed=13207;
  const random=(p)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  const assert=(x)=>{if(!x)throw Error("identity failed");};
  for(const p of [3,5,7,11,17,19,31]){
    const m=(x)=>((x%p)+p)%p;
    const sq=(w,a,b)=>m((a[0]-b[0])**2+w*(a[1]-b[1])**2);
    const area=(a,b,c)=>m((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]));
    const cross=(w,a,b,c,d)=>m(sq(w,a,d)+sq(w,b,c)-sq(w,a,c)-sq(w,b,d));
    const mixed=(w,A,B)=>m(cross(w,A[0],A[1],B[0],B[1])*cross(w,A[0],A[2],B[0],B[2])-cross(w,A[0],A[1],B[0],B[2])*cross(w,A[0],A[2],B[0],B[1]));
    const delta=(w,A)=>{const [a,b,c]=A;let u=sq(w,a,b),v=sq(w,a,c),z=sq(w,b,c);return m(4*u*v-(u+v-z)**2);};
    const check=(w,A,B)=>{
      let a=area(...A),b=area(...B),x=delta(w,A),y=delta(w,B),k=mixed(w,A,B);
      assert(x===m(4*w*a*a));assert(y===m(4*w*b*b));assert(k===m(4*w*a*b));factorChecks+=3;
      assert(m(k*k)===m(x*y));pairs++;
      return [x,y,k];
    };
    if(p<=5){
      let T=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++)T.push([[0,0],[a,b],[c,d]]);
      for(let w=0;w<p;w++)for(const A of T)for(const B of T)check(w,A,B);
    }
    for(let i=0;i<20000;i++){
      const tri=()=>Array.from({length:3},()=>[random(p),random(p)]);
      let w=random(p),A=tri(),B=tri(),C=tri();
      let [x,y,k]=check(w,A,B);
      let [,z,l]=check(w,B,C);
      let [,,r]=check(w,A,C);
      assert(m(k*l)===m(y*r));chains++;
    }
    const roots=new Set(Array.from({length:p},(_,z)=>m(z*z)));
    if(!roots.has(3%p)){
      for(let t=1;t<p;t++)for(let s=1;s<p;s++){
        for(let k=0;k<p;k++){assert(m(k*k)!==m(12*t*t*s*s));synthetic++;}
        forbidden++;
      }
    }
  }
  return {pairs,chains,factorChecks,forbidden,synthetic,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
