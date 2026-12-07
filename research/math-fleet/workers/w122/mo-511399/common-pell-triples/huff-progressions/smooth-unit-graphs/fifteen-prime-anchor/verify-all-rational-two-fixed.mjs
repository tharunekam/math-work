// All values are exact rational numbers in reduced form.
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function q(n,d=1n) {
  n=BigInt(n); d=BigInt(d);
  if (!d) throw Error('zero denominator');
  if (d<0n) {n=-n;d=-d;}
  const g=gcd(abs(n),d);
  return [n/g,d/g];
}
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const sq=a=>mul(a,a);
const lt=([a,b],[c,d])=>a*d<c*b;
function eq(a,b) {
  if (a[0]!==b[0] || a[1]!==b[1]) throw Error('rational identity');
}
function power(a,n) {
  let v=q(1);
  for (;n;n=Math.floor(n/2)) {
    if (n%2) v=mul(v,a);
    a=sq(a);
  }
  return v;
}
function cheb(j,x) {
  let a=q(1),b=x;
  for (let n=1;n<j;n++) [a,b]=[b,sub(mul(mul(q(2),x),b),a)];
  return j?b:a;
}
function sum(items) {return items.reduce(add,q(0));}
function choose(n,k) {
  if (k<0 || k>n) return 0n;
  let a=1n;
  for (let i=1;i<=k;i++) a=a*BigInt(n+1-i)/BigInt(i);
  return a;
}
function sqrtSeries(poly,n) {
  const f=[q(1)];
  for (let i=1;i<=n;i++) {
    const terms=[];
    for (let j=1;j<i;j++) terms.push(mul(f[j],f[i-j]));
    f.push(div(sub(poly[i]??q(0),sum(terms)),q(2)));
  }
  return f;
}
function polynomialProduct(a,b) {
  const v=Array.from({length:a.length+b.length-1},()=>q(0));
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) v[i+j]=add(v[i+j],mul(a[i],b[j]));
  return v;
}

export function verify() {
  const checks={factorization:0,units:0,truncations:0,coefficients:0,lowDegrees:0};
  for (let a=1n;a<=6n;a++) for (let b=a+1n;b<=9n;b++)
    for (let c=-7n;c<=10n;c++) for (let w=-3n;w<=4n;w++) {
      const t=a*b,H=c-a-b+(c-a)*(c-b)*w;
      const lhs=(t+a*H)*(t+b*H)*(t+c*H);
      const rhs=t*(c-a)**2n*(c-b)**2n*(1n+c*w)*(1n+(c-a)*w)*(1n+(c-b)*w);
      if (lhs!==rhs) throw Error('three shifts');
      checks.factorization++;
    }
  for (const z of [q(2),q(5,3),q(7,4),q(11,5)]) {
    const zi=div(q(1),z),v=div(add(sq(z),sq(zi)),q(2));
    for (let j=1;j<=41;j+=2) {
      const u=power(z,j),ui=div(q(1),u),T=cheb(j,v);
      const P=div(sub(u,ui),sub(z,zi)),Q=div(add(u,ui),add(z,zi));
      eq(mul(sub(v,q(1)),sq(P)),sub(T,q(1)));
      eq(mul(add(v,q(1)),sq(Q)),add(T,q(1)));
      checks.units++;
    }
  }
  for (let h=1n;h<=8n;h++) for(let k=h+1n;k<=12n;k++) {
    const t=q(k+h,k-h),base=[q(1),mul(q(-2),t),q(1)],f=sqrtSeries(base,30);
    const binom=sqrtSeries([q(1),q(-1)],30);
    for (let n=2;n<=30;n++) {
      const terms=[];
      for (let l=1;l<=n;l++) terms.push(mul(mul(neg(binom[l]),power(mul(q(2),sub(t,q(1))),l)),q(choose(n+l-2,2*l-2))));
      eq(neg(f[n]),sum(terms));
      if (n>2 && !lt(f[n],f[n-1])) throw Error('strict coefficient inequality');
      checks.coefficients++;
    }
    for(let a=1n;a<=4n;a++) for(let b=a+1n;b<=7n;b++) {
      const alpha=q(b-a,2n*a*b),beta=q(a+b,2n*a*b),r=q(-1,h),s=q(-1,k);
      for(const j of [5,7,11,19,29]) {
        const middle=Array.from({length:2*j+1},()=>q(0));
        middle[0]=q(1);middle[j]=div(mul(q(-2),beta),alpha);middle[2*j]=q(1);
        const poly=polynomialProduct(base,middle);
        poly[j+1]=add(poly[j+1],div(q(8),mul(alpha,sub(s,r))));
        const formal=sqrtSeries(poly,j-1);
        for (let n=0;n<j;n++) eq(formal[n],f[n]);
        if (!lt(formal[j-1],formal[2])) throw Error('reciprocal equality survived');
        checks.truncations++;
      }
      const slope=q(h*k*(b-a),a*b*(k-h)),intercept=q(b*h-a*k,a*b*(k-h));
      if (!lt(sq(intercept),slope)) throw Error('affine discriminant');
      const u=q(8n*h*k,3),w=q(2n*(h+k)),m=q(h+k,2n*h*k),delta=q(k-h,2n*h*k);
      eq(div(w,u),mul(q(3,2),m));
      eq(div(q(2),u),mul(q(3,4),sub(sq(m),sq(delta))));
      const squareAtS=sq(add(q(1),add(mul(w,s),mul(u,sq(s)))));
      eq(squareAtS,sq(add(q(-1),q(2n*h,3n*k))));
      if (!lt(squareAtS,q(1)) || !lt(q(1),add(q(1),q(1,b*k)))) throw Error('cubic endpoint');
      checks.lowDegrees++;
    }
  }
  return checks;
}

const outcome=verify();
console.log(JSON.stringify(outcome,null,2));
