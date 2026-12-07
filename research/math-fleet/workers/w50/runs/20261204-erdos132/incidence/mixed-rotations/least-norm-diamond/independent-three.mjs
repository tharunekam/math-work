import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
function certifyRealOrder(M, K) {
    const scale = 10n ** 60n;

    function at(k) {
      let l = 0n,
        h = 0n,
        t = k;
      for (let i = 0; i < 110; i++) {
        const v = scale / (t * BigInt(2 * i + 1));
        if (i % 2) {
          l -= v + 1n;
          h -= v
        } else {
          l += v;
          h += v + 1n
        }
        t *= k * k
      }
      return [l - 1n, h + 1n]
    }
    const a = at(5n),
      b = at(239n),
      l = 16n * a[0] - 4n * b[1],
      h = 16n * a[1] - 4n * b[0],
      pi = (l + h) / 2n;
    if (h - l > 3000n) throw Error('pi');

    function cosine(i) {
      const k = Math.min(i, M - i),
        pos = 4 * k <= M;
      const x = pi * BigInt(pos ? 2 * k : M - 2 * k) / BigInt(M);
      let term = scale,
        v = scale;
      for (let j = 1; j <= 60; j++) {
        term = term * x * x / (scale * scale * BigInt(2 * j * (2 * j - 1)));
        v += j % 2 ? -term : term
      }
      return pos ? v : -v
    }
    const c = Array.from({
      length: K.D
    }, (_, i) => cosine(i));
    return function sign(v) {
      if (K.eq(v, K.zero)) return 0;
      let s = 0n,
        e = 0n;
      for (let j = 0; j < v.v.length; j++) {
        s += c[j] * v.v[j];
        e += (v.v[j] < 0n ? -v.v[j] : v.v[j]) * 8192n
      }
      if (s > e) return 1;
      if (s < -e) return -1;
      throw Error('unresolved algebraic sign')
    }
  }
function crosscheckThree(cyclotomic,realSign){
  // Independently construct GF(81) as an explicit Kummer quadratic over GF(9).
  // First use i^2=-1 over F3. Choose any nonsquare in GF(9) by enumeration.
  const m3=a=>(a%3+3)%3,add9=(a,b)=>m3(a%3+b%3)+3*m3(Math.floor(a/3)+Math.floor(b/3)),neg9=a=>m3(-a%3)+3*m3(-Math.floor(a/3)),mul9=(a,b)=>{const x=a%3,y=Math.floor(a/3),u=b%3,v=Math.floor(b/3);return m3(x*u-y*v)+3*m3(x*v+y*u)};
  const squares=new Set(Array.from({length:9},(_,i)=>mul9(i,i))),s=Array.from({length:8},(_,i)=>i+1).find(i=>!squares.has(i));
  const A=(a,b)=>add9(a%9,b%9)+9*add9(Math.floor(a/9),Math.floor(b/9)),N=a=>neg9(a%9)+9*neg9(Math.floor(a/9)),M=(a,b)=>{const x=a%9,y=Math.floor(a/9),u=b%9,v=Math.floor(b/9);return add9(mul9(x,u),mul9(s,mul9(y,v)))+9*add9(mul9(x,v),mul9(y,u))};
  const pw=(a,e)=>{let t=1;for(let i=0;i<(e%80+80)%80;i++)t=M(t,a);return t},inv=x=>pw(x,-1),powers=Array.from({length:81},(_,i)=>Array.from({length:81},(_,j)=>M(i,j)));
  const grid=Array.from({length:80},(_,i)=>i+1),prims=grid.filter(a=>pw(a,10)===1&&pw(a,5)!==1&&pw(a,2)!==1);
  const stats=[];
  for(const g of prims){const ok=new Set();for(const sign of [-1,1])for(const k of [2,3])for(const [a,b] of [[k,-4],[-4,k]])ok.add(pw(g,sign*a)+','+pw(g,sign*b));
    const choices=new Map();for(const b of grid)for(const c of grid)if(b!==1&&c!==1&&b!==c){let count=0;for(const q of grid)if(q!==1){const target=A(1,N(q)),one=powers[b][q]===1||ok.has(b+','+q),two=powers[c][q]===1||ok.has(c+','+q);if((one||two)&&(one||target===b)&&(two||target===c))count++}choices.set(b+','+c,count)}
    let survivors=0,triples=0;for(let b=2;b<=80;b++)for(let c=b+1;c<=80;c++){triples++;if(choices.get(b+','+c)&&choices.get(inv(b)+','+M(c,inv(b)))&&choices.get(inv(c)+','+M(b,inv(c))))survivors++}if(survivors)throw Error('residue branch');stats.push({primitive:g,triples,survivors});
  }
  const K=cyclotomic(30),sg=realSign(30,K),checks=[];for(let a=1;a<5;a++){let fresh=0;const pins=[K.zero,K.one,K.z(5),K.z(a)];for(let j=0;j<30;j++){const y=K.add(K.z(a),K.z(j));if(pins.some(x=>K.eq(x,y)))continue;let good=true;for(const x of pins){const w=K.sub(y,x),n=K.U.reduce((n,k)=>K.mul(n,K.sigma(w,k)),K.one);if(!K.eq(n,K.one)||sg(K.sub(K.one,K.abs2(w)))<0)good=false}if(good)fresh++}if(fresh)throw Error('off-triangle neighbor');checks.push(fresh)}const J=cyclotomic(24),u=J.sub(J.sub(J.z(1),J.z(2)),J.one),norm=J.U.reduce((p,k)=>J.mul(p,J.sigma(u,k)),J.one);if(!J.eq(norm,J.cn(4)))throw Error('24 norm');
  return {quadraticNonsquareInF9:s,primitiveImages:stats,triangleGridNewNeighbors:checks,exceptionNorm:'4'};
}
console.log(JSON.stringify(crosscheckThree(cyclotomic,certifyRealOrder),null,2));
