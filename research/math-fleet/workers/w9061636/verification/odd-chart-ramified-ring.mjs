// Direct arithmetic in (Z/625)[z,b]/(Phi_5(z), b^5+12y).
// The integral odd chart uses this degree-twenty suborder of the full
// degree-forty field. The ordinate multiplier eta does not occur in its polynomial.
function runOddTowerTests() {
  const modulus = 625;
  const mod = x => (x % modulus + modulus) % modulus;
  const field = x => (x % 5 + 5) % 5;
  const yValues = [-19,-17,-16,-11,-9,-8,-6,-4,4,6,8,9,11,16,17,19].filter(y => [11,21].includes(((y**4)%25+25)%25));
  const kValues = [-11,-3,-1,1,2,7,19];
  const total = {modulus, signed_y:yValues, signed_k:kValues, cases:0, checked_hensel_roots:0,
    checked_sextic_coefficients:0, checked_quintic_coefficients:0, checked_unit_differences:0};
  for (const y of yValues) {
    const a=mod(-12*y);
    const scalar=n=>[mod(n),...Array(19).fill(0)];
    const zero=scalar(0),one=scalar(1);
    const monom=n=>{const t=scalar(0);t[n]=1;return t};
    const z=monom(1),b=monom(4);
    const add=(x,v)=>x.map((t,i)=>mod(t+v[i]));
    const times=(n,x)=>x.map(t=>mod(n*t));
    const sub=(x,v)=>add(x,times(-1,v));
    const eq=(x,v)=>x.every((t,i)=>t===v[i]);
    const assert=(ok,msg)=>{if(!ok)throw Error(msg+" y="+y)};
    const reducers=[];
    for(let i=0;i<20;i++)for(let j=0;j<20;j++){
      const iz=i%4+j%4, ib=(i>>2)+(j>>2), c=ib>=5?a:1;
      const izmod=iz%5, jb=(ib%5)*4;
      reducers.push(izmod===4?[[jb,-c],[jb+1,-c],[jb+2,-c],[jb+3,-c]]:[[jb+izmod,c]]);
    }
    const mul=(x,v)=>{
      const out=Array(20).fill(0);for(let i=0;i<20;i++)if(x[i])for(let j=0;j<20;j++)if(v[j])
        for(const [k,c] of reducers[20*i+j])out[k]+=x[i]*v[j]*c;
      return out.map(mod);
    };
    const pow=(x,n)=>{let v=one;while(n){if(n%2)v=mul(v,x);x=mul(x,x);n=Math.floor(n/2)}return v};
    const red=x=>field(x.reduce((sum,c,i)=>sum+c*(a%5)**(i>>2),0));
    const inv=x=>{const r=red(x);assert(r!==0,"nonunit");let s=scalar([0,1,3,2,4][r]);
      for(let i=0;i<6;i++)s=mul(s,sub(scalar(2),mul(x,s)));
      assert(eq(mul(x,s),one),"inverse");return s;};
    const evalPoly=(P,x)=>P.reduceRight((res,c)=>add(mul(res,x),c),zero);
    const prodPoly=(P,Q)=>{const res=Array.from({length:P.length+Q.length-1},()=>zero);
      for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)res[i+j]=add(res[i+j],mul(P[i],Q[j]));return res;};
    const hensel=P=>{const derivative=P.slice(1).map((c,i)=>times(i+1,c));let t=zero;
      for(let i=0;i<8 && !eq(evalPoly(P,t),zero);i++)t=sub(t,mul(evalPoly(P,t),inv(evalPoly(derivative,t))));
      assert(eq(evalPoly(P,t),zero),"Hensel residual");return t;};
    const lambda=sub(z,one),bi=inv(b);
    const fiveOverLambda=times(-1,add(add(pow(z,3),times(2,pow(z,2))),add(times(3,z),scalar(4))));
    assert(eq(mul(lambda,fiveOverLambda),scalar(5)),"five/lambda");
    for(const k of kValues){
      const P6=[scalar(125*k*k),scalar(-a),zero,scalar(50*k),zero,zero,one],s=hensel(P6);
      const r=[],T=[],E=[];for(let j=0;j<5;j++){
        const U=mul(b,pow(z,j)),G=[add(times(2*k,pow(U,3)),scalar(5*k*k)),add(scalar(a),times(30*k,pow(U,2))),
          add(times(15,pow(U,4)),times(150*k,U)),add(times(100,pow(U,3)),scalar(250*k)),
          times(375,pow(U,2)),times(750,U),scalar(625)];
        T.push(hensel(G));r.push(add(U,times(5,T[j])));
        assert(eq(evalPoly(P6,r[j]),zero),"original sextic");
        let sum=zero;for(let n=0;n<j;n++)sum=add(sum,pow(z,n));
        const D=add(mul(b,sum),mul(fiveOverLambda,sub(T[j],T[0])));
        assert(eq(mul(lambda,D),sub(r[j],r[0])),"normalized branch");
        E.push(mul(D,bi));assert(red(E[j])===j,"residue label");
      }
      const fact=[s,...r].reduce((p,t)=>prodPoly(p,[times(-1,t),one]),[one]);
      for(let i=0;i<P6.length;i++)assert(eq(fact[i],P6[i]),"sextic factorization");
      const A=mul(sub(r[0],s),bi),L=E.slice(1).reduce((l,t)=>mul(l,times(-1,t)),A);
      assert(red(A)===1 && red(L)===4,"leading coefficient");
      const roots=[mul(L,mul(times(-1,lambda),inv(A))),...E.slice(1).map(t=>mul(L,inv(t)))];
      assert(roots.map(red).join(",")==="0,4,2,3,1","odd branch labels");
      const odd=roots.reduce((p,t)=>prodPoly(p,[times(-1,t),one]),[one]);
      const H=E.slice(1).reduce((p,t)=>prodPoly(p,[one,times(-1,t)]),[lambda,A]);
      for(let i=0;i<6;i++)assert(eq(mul(odd[i],pow(L,i)),mul(pow(L,4),H[i])),"odd polynomial coefficient");
      for(let i=0;i<5;i++)for(let j=0;j<i;j++)inv(sub(roots[i],roots[j]));
      total.cases++;total.checked_hensel_roots+=6;total.checked_sextic_coefficients+=7;
      total.checked_quintic_coefficients+=6;total.checked_unit_differences+=10;
    }
  }
  return total;
}

console.log(JSON.stringify(runOddTowerTests(),null,2));
